module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj,
   "Distributional Quantum Query Complexity", arXiv:2610.06835,
   https://arxiv.org/abs/2610.06835. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06835.QueryModel
public import Papers.arxiv_2610_06835.Fidelity
import Mathlib.Topology.Instances.Matrix

/-!
# Witness Sets, Polar Decomposition, Uhlmann's Theorem, and Full Input Reading

This module formalizes foundational tools for Section 3.1 of arXiv:2610.06835:
- Polar decomposition and Uhlmann's purification theorem;
- Full input reading in `|ι|` queries (`canConvert_allOnes_one_of_injective`);
- Witness sets `W_f^μ` (`witnessSet`), support-restricted witnesses `Ŵ_f^μ` (`suppWitnessSet`),
  and valid Gram sets `G_ε^μ(f)` (`validGramSet`), with convexity and compactness
  (`lem:compactness-gmueps`).
-/

public section

namespace Papers.arxiv_2610_06835

open Matrix ComplexOrder Cslib.Quantum
open scoped BigOperators InnerProductSpace MatrixOrder

/-! ### Polar decomposition and Uhlmann's theorem -/

section PolarAndUhlmann

variable {α β Dom : Type*}

private lemma posSemidef_mul_conjTranspose_self [Fintype β] (X : Matrix α β ℂ) :
    (X * Xᴴ).PosSemidef := by
  simpa using Matrix.posSemidef_conjTranspose_mul_self Xᴴ

private lemma trace_fromBlocks_diag [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix α β ℂ) (C : Matrix β α ℂ) (D : Matrix β β ℂ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks]

/-- Left-multiplying by a unitary preserves the trace norm. -/
lemma traceNorm_unitary_mul [Fintype α] [DecidableEq α]
    {U A : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    (U * A).traceNorm = A.traceNorm := by
  have hUu : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  have hprod : (U * A)ᴴ * (U * A) = Aᴴ * A := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hUu, Matrix.one_mul]
  simp only [Matrix.traceNorm, hprod]

/-- Right-multiplying by a unitary preserves the trace norm. -/
lemma traceNorm_mul_unitary [Fintype α] [DecidableEq α]
    {A U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    (A * U).traceNorm = A.traceNorm := by
  have hUh : Uᴴ ∈ Matrix.unitaryGroup α ℂ := by
    have h1 := (Matrix.mem_unitaryGroup_iff).mp hU
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using h1
  rw [← traceNorm_conjTranspose, Matrix.conjTranspose_mul, traceNorm_unitary_mul hUh,
    traceNorm_conjTranspose]

/-- Reindexing a square matrix by an equivalence preserves trace norm. -/
lemma traceNorm_submatrix_equiv [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : β ≃ α) (M : Matrix α α ℂ) :
    (M.submatrix e e).traceNorm = M.traceNorm := by
  have hmul : (M.submatrix e e)ᴴ * (M.submatrix e e) = (Mᴴ * M).submatrix e e := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  have hR : (CFC.sqrt (Mᴴ * M)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hRs : ((CFC.sqrt (Mᴴ * M)).submatrix e e).PosSemidef := hR.submatrix e
  have hsq : ((CFC.sqrt (Mᴴ * M)).submatrix e e) * ((CFC.sqrt (Mᴴ * M)).submatrix e e) =
      (Mᴴ * M).submatrix e e := by
    rw [Matrix.submatrix_mul_equiv,
      CFC.sqrt_mul_sqrt_self (Mᴴ * M)
        (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self M))]
  have hsqrt : CFC.sqrt ((Mᴴ * M).submatrix e e) = (CFC.sqrt (Mᴴ * M)).submatrix e e :=
    (CFC.sqrt_eq_iff _ _
      (Matrix.nonneg_iff_posSemidef.mpr ((Matrix.posSemidef_conjTranspose_mul_self M).submatrix e))
      (Matrix.nonneg_iff_posSemidef.mpr hRs)).mpr hsq
  simp only [Matrix.traceNorm, hmul, hsqrt, Matrix.trace, Matrix.diag]
  congr 1
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Left polar decomposition: every square complex matrix `M` factors as `M = V * √(Mᴴ M)`
with `V` unitary. -/
theorem exists_polar_decomp [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) :
    ∃ V : Matrix α α ℂ, V ∈ Matrix.unitaryGroup α ℂ ∧ M = V * CFC.sqrt (Mᴴ * M) := by
  let P : Matrix α α ℂ := CFC.sqrt (Mᴴ * M)
  have hPpsd : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hP2 : Pᴴ * P = Mᴴ * M := by
    rw [hPpsd.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self (Mᴴ * M)
      (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self M))
  let u : α → EuclideanSpace ℂ α := fun j => (EuclideanSpace.equiv α ℂ).symm fun i => P i j
  let v : α → EuclideanSpace ℂ α := fun j => (EuclideanSpace.equiv α ℂ).symm fun i => M i j
  have hgram : ∀ x y : α, inner ℂ (u x) (u y) = inner ℂ (v x) (v y) := fun x y => by
    rw [inner_eq_star_dotProduct_left, inner_eq_star_dotProduct_left]
    have hxy := congrFun (congrFun hP2 x) y
    simpa [u, v, dotProduct, Matrix.mul_apply, conjTranspose_apply] using hxy
  obtain ⟨V, hV, hVmap⟩ := exists_unitary_of_same_gram u v hgram
  refine ⟨V, hV, ?_⟩
  ext i j
  have hcol := congrFun (congrArg (EuclideanSpace.equiv α ℂ) (hVmap j)) i
  simpa [applyMat_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, u, v] using hcol.symm

/-- Right polar decomposition: every square complex matrix `M` factors as `M = √(M Mᴴ) * W`
with `W` unitary. -/
theorem exists_right_polar_decomp [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) :
    ∃ W : Matrix α α ℂ, W ∈ Matrix.unitaryGroup α ℂ ∧ M = CFC.sqrt (M * Mᴴ) * W := by
  obtain ⟨V, hV, hM⟩ := exists_polar_decomp Mᴴ
  rw [Matrix.conjTranspose_conjTranspose] at hM
  have hVh : Vᴴ ∈ Matrix.unitaryGroup α ℂ := by
    have h1 := (Matrix.mem_unitaryGroup_iff).mp hV
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using h1
  refine ⟨Vᴴ, hVh, ?_⟩
  have hsqrtH : (CFC.sqrt (M * Mᴴ)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hconj := congrArg Matrix.conjTranspose hM
  rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, hsqrtH.eq] at hconj
  exact hconj

/-- `CFC.sqrt` of a block-diagonal matrix `fromBlocks A 0 0 D` (for PSD `A`, `D`). -/
lemma cfc_sqrt_fromBlocks_diag [Fintype α] [Fintype β]
    {A : Matrix α α ℂ} {D : Matrix β β ℂ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    let _ := Classical.decEq α; let _ := Classical.decEq β
    CFC.sqrt (Matrix.fromBlocks A 0 0 D) =
      Matrix.fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt D) := by
  classical
  have hRA : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hRD : (CFC.sqrt D).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hBpsd : (Matrix.fromBlocks (CFC.sqrt A) (0 : Matrix α β ℂ) 0 (CFC.sqrt D)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z => ?_⟩
    · ext i j
      cases i <;> cases j <;>
        simp [conjTranspose_apply, hRA.isHermitian.apply, hRD.isHermitian.apply]
    · have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hRA).2 (fun a => z (Sum.inl a))
      have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hRD).2 (fun b => z (Sum.inr b))
      have heq : star z ⬝ᵥ (Matrix.fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt D) *ᵥ z) =
          star (fun a => z (Sum.inl a)) ⬝ᵥ (CFC.sqrt A *ᵥ (fun a => z (Sum.inl a))) +
          star (fun b => z (Sum.inr b)) ⬝ᵥ (CFC.sqrt D *ᵥ (fun b => z (Sum.inr b))) := by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks]
      rw [heq]; exact add_nonneg h1 h2
  have hsq : Matrix.fromBlocks (CFC.sqrt A) (0 : Matrix α β ℂ) 0 (CFC.sqrt D) *
      Matrix.fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt D) = Matrix.fromBlocks A 0 0 D := by
    rw [Matrix.fromBlocks_multiply]
    simp [CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA),
      CFC.sqrt_mul_sqrt_self D (Matrix.nonneg_iff_posSemidef.mpr hD)]
  have hMpsd : (Matrix.fromBlocks A (0 : Matrix α β ℂ) 0 D).PosSemidef := by
    rw [← hsq]
    have := Matrix.posSemidef_conjTranspose_mul_self
      (Matrix.fromBlocks (CFC.sqrt A) (0 : Matrix α β ℂ) 0 (CFC.sqrt D))
    simpa [hBpsd.isHermitian.eq] using this
  exact (CFC.sqrt_eq_iff (Matrix.fromBlocks A 0 0 D)
    (Matrix.fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt D))
    (Matrix.nonneg_iff_posSemidef.mpr hMpsd)
    (Matrix.nonneg_iff_posSemidef.mpr hBpsd)).mpr hsq

/-- Trace norm of `fromBlocks 0 0 0 C` equals `C.traceNorm`. -/
lemma traceNorm_fromBlocks_zero_br [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (C : Matrix β β ℂ) :
    (Matrix.fromBlocks (0 : Matrix α α ℂ) 0 0 C).traceNorm = C.traceNorm := by
  have hsub : (Matrix.fromBlocks (0 : Matrix α α ℂ) 0 0 C).submatrix
      (Equiv.sumComm β α) (Equiv.sumComm β α) = Matrix.fromBlocks C 0 0 0 := by
    ext i j; cases i <;> cases j <;> simp [Matrix.fromBlocks]
  rw [← traceNorm_submatrix_equiv (Equiv.sumComm β α), hsub, traceNorm_fromBlocks_zero]
  simp [Matrix.traceNorm, CFC.sqrt_zero]

/-- Trace norm of an off-diagonal Hermitian block matrix `fromBlocks 0 X Xᴴ 0`. -/
lemma traceNorm_fromBlocks_offDiag [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Matrix α β ℂ) :
    (Matrix.fromBlocks (0 : Matrix α α ℂ) X Xᴴ 0).traceNorm =
      (CFC.sqrt (X * Xᴴ)).trace.re + (CFC.sqrt (Xᴴ * X)).trace.re := by
  have hH : (Matrix.fromBlocks (0 : Matrix α α ℂ) X Xᴴ 0)ᴴ =
      Matrix.fromBlocks 0 X Xᴴ 0 := by
    simp [Matrix.fromBlocks_conjTranspose]
  have hsq : (Matrix.fromBlocks (0 : Matrix α α ℂ) X Xᴴ 0)ᴴ *
      Matrix.fromBlocks 0 X Xᴴ 0 =
      Matrix.fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X) := by
    rw [hH, Matrix.fromBlocks_multiply]; simp
  rw [Matrix.traceNorm, hsq,
    cfc_sqrt_fromBlocks_diag (posSemidef_mul_conjTranspose_self X)
      (Matrix.posSemidef_conjTranspose_mul_self X),
    trace_fromBlocks_diag, Complex.add_re]

/-- Key rectangular trace-norm / fidelity identity: `‖Bᴴ A‖_tr = F(A Aᴴ, B Bᴴ)`. -/
theorem traceNorm_conjTranspose_mul_eq_rootFidelity [Fintype Dom] [DecidableEq Dom]
    [Fintype β] [DecidableEq β] (A B : Matrix Dom β ℂ) :
    (Bᴴ * A).traceNorm = rootFidelity (A * Aᴴ) (B * Bᴴ) := by
  let At : Matrix (Dom ⊕ β) (Dom ⊕ β) ℂ := Matrix.fromBlocks 0 A 0 0
  let Bt : Matrix (Dom ⊕ β) (Dom ⊕ β) ℂ := Matrix.fromBlocks 0 B 0 0
  have hAA : At * Atᴴ = Matrix.fromBlocks (A * Aᴴ) 0 0 0 := by
    simp [At, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  have hBB : Bt * Btᴴ = Matrix.fromBlocks (B * Bᴴ) 0 0 0 := by
    simp [Bt, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  have hBA : Btᴴ * At = Matrix.fromBlocks 0 0 0 (Bᴴ * A) := by
    simp [At, Bt, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  obtain ⟨WA, hWA, hAt⟩ := exists_right_polar_decomp At
  obtain ⟨WB, hWB, hBt⟩ := exists_right_polar_decomp Bt
  have hWBh : WBᴴ ∈ Matrix.unitaryGroup (Dom ⊕ β) ℂ := by
    have h1 := (Matrix.mem_unitaryGroup_iff).mp hWB
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using h1
  have hsqrtB_H : (CFC.sqrt (Bt * Btᴴ)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hBtAt : Btᴴ * At = WBᴴ * (CFC.sqrt (Bt * Btᴴ) * CFC.sqrt (At * Atᴴ)) * WA := by
    conv_lhs => rw [hBt, hAt]
    rw [Matrix.conjTranspose_mul, hsqrtB_H.eq]
    simp only [Matrix.mul_assoc]
  have htn1 : (Btᴴ * At).traceNorm = (Bᴴ * A).traceNorm := by
    rw [hBA, traceNorm_fromBlocks_zero_br]
  have htn2 : (Btᴴ * At).traceNorm =
      (CFC.sqrt (Bt * Btᴴ) * CFC.sqrt (At * Atᴴ)).traceNorm := by
    rw [hBtAt, traceNorm_mul_unitary hWA, traceNorm_unitary_mul hWBh]
  have hApsd : (A * Aᴴ).PosSemidef := posSemidef_mul_conjTranspose_self A
  have hBpsd : (B * Bᴴ).PosSemidef := posSemidef_mul_conjTranspose_self B
  have htn3 : (CFC.sqrt (Bt * Btᴴ) * CFC.sqrt (At * Atᴴ)).traceNorm =
      rootFidelity (B * Bᴴ) (A * Aᴴ) := by
    rw [hAA, hBB, cfc_sqrt_fromBlocks_diag hApsd Matrix.PosSemidef.zero,
      cfc_sqrt_fromBlocks_diag hBpsd Matrix.PosSemidef.zero, Matrix.fromBlocks_multiply]
    simp only [CFC.sqrt_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rw [traceNorm_fromBlocks_zero]
    have h0 : (0 : Matrix β β ℂ).traceNorm = 0 := by simp [Matrix.traceNorm, CFC.sqrt_zero]
    rw [h0, add_zero]
    rfl
  rw [← htn1, htn2, htn3, rootFidelity_symm]

/-- Rectangular singular-value trace equality `Tr(√(X Xᴴ)).re = Tr(√(Xᴴ X)).re`. -/
lemma trace_sqrt_mul_conjTranspose_eq [Fintype α] [Fintype β]
    (X : Matrix α β ℂ) :
    let _ := Classical.decEq α; let _ := Classical.decEq β
    (CFC.sqrt (X * Xᴴ)).trace.re = (CFC.sqrt (Xᴴ * X)).trace.re := by
  classical
  let Xt : Matrix (α ⊕ β) (α ⊕ β) ℂ := Matrix.fromBlocks 0 X 0 0
  have h1 : Xtᴴ * Xt = Matrix.fromBlocks 0 0 0 (Xᴴ * X) := by
    simp [Xt, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  have h2 : Xt * Xtᴴ = Matrix.fromBlocks (X * Xᴴ) 0 0 0 := by
    simp [Xt, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  have htn : Xt.traceNorm = Xtᴴ.traceNorm := (traceNorm_conjTranspose Xt).symm
  simp only [Matrix.traceNorm, Matrix.conjTranspose_conjTranspose, h1, h2] at htn
  rw [cfc_sqrt_fromBlocks_diag Matrix.PosSemidef.zero (Matrix.posSemidef_conjTranspose_mul_self X),
    cfc_sqrt_fromBlocks_diag (posSemidef_mul_conjTranspose_self X) Matrix.PosSemidef.zero,
    trace_fromBlocks_diag, trace_fromBlocks_diag] at htn
  simpa [CFC.sqrt_zero] using htn.symm

/-- Purification amplitude matrix `A[x, b] = (ψ x) b`. -/
@[expose] noncomputable def ampMat
    (ψ : Dom → EuclideanSpace ℂ β) : Matrix Dom β ℂ :=
  Matrix.of fun x b => (ψ x : β → ℂ) b

/-- `(ampMat ψ * (ampMat ψ)ᴴ) x y = ⟨ψ_y | ψ_x⟩`. -/
lemma ampMat_mul_conjTranspose_apply [Fintype β]
    (ψ : Dom → EuclideanSpace ℂ β) (x y : Dom) :
    (ampMat ψ * (ampMat ψ)ᴴ) x y = inner ℂ (ψ y) (ψ x) := by
  rw [inner_eq_star_dotProduct_left]
  simp only [Matrix.mul_apply, conjTranspose_apply, ampMat, Matrix.of_apply, dotProduct,
    Pi.star_apply]
  refine Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- Uhlmann's inequality: for any purifications `ψ, φ : Dom → ℂ^β`,
`|∑_x ⟨φ_x | ψ_x⟩| ≤ F(A Aᴴ, B Bᴴ)`. -/
theorem uhlmann_inner_le [Fintype Dom] [DecidableEq Dom] [Fintype β]
    (ψ φ : Dom → EuclideanSpace ℂ β) :
    ‖∑ x : Dom, inner ℂ (φ x) (ψ x)‖ ≤
      rootFidelity (ampMat ψ * (ampMat ψ)ᴴ) (ampMat φ * (ampMat φ)ᴴ) := by
  classical
  let A := ampMat ψ
  let B := ampMat φ
  have htr : ∑ x : Dom, inner ℂ (φ x) (ψ x) = hsInner (1 : Matrix β β ℂ) (Bᴴ * A) := by
    rw [hsInner_def, Matrix.conjTranspose_one, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, A, B, ampMat,
      Matrix.of_apply, inner_eq_star_dotProduct_left, dotProduct, Pi.star_apply]
    rw [Finset.sum_comm]
  rw [htr, ← traceNorm_conjTranspose_mul_eq_rootFidelity A B]
  have h1 := norm_hsInner_le_opNorm_mul_traceNorm (1 : Matrix β β ℂ) (Bᴴ * A)
  have hop1 : opNorm (1 : Matrix β β ℂ) ≤ 1 := by
    rw [opNorm_le_iff_loewner Matrix.isHermitian_one zero_le_one]
    refine ⟨?_, by simp⟩
    rw [Matrix.le_iff]
    have h2 : (1 : Matrix β β ℂ) - -(((1 : ℝ) : ℂ) • (1 : Matrix β β ℂ)) =
        (1 : Matrix β β ℂ) + 1 := by simp [sub_neg_eq_add]
    rw [h2]
    exact Matrix.PosSemidef.one.add Matrix.PosSemidef.one
  calc ‖hsInner (1 : Matrix β β ℂ) (Bᴴ * A)‖
      ≤ opNorm (1 : Matrix β β ℂ) * (Bᴴ * A).traceNorm := h1
    _ ≤ 1 * (Bᴴ * A).traceNorm :=
        mul_le_mul_of_nonneg_right hop1 (Matrix.traceNorm_nonneg _)
    _ = (Bᴴ * A).traceNorm := one_mul _

/-- Uhlmann's theorem (max-over-unitaries attainment): there exists a unitary `U ∈ U(β)`
such that `|∑_x ⟨φ_x | U ψ_x⟩| = F(A Aᴴ, B Bᴴ)`. -/
theorem uhlmann_exists_unitary [Fintype Dom] [DecidableEq Dom] [Fintype β] [DecidableEq β]
    (ψ φ : Dom → EuclideanSpace ℂ β) :
    ∃ U : Matrix β β ℂ, U ∈ Matrix.unitaryGroup β ℂ ∧
      ‖∑ x : Dom, inner ℂ (φ x) (applyMat U (ψ x))‖ =
        rootFidelity (ampMat ψ * (ampMat ψ)ᴴ) (ampMat φ * (ampMat φ)ᴴ) := by
  let A := ampMat ψ
  let B := ampMat φ
  let M : Matrix β β ℂ := Bᴴ * A
  obtain ⟨V, hV, hM⟩ := exists_polar_decomp M
  let U : Matrix β β ℂ := (Vᴴ)ᵀ
  have hVu : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hV
  have hU : U ∈ Matrix.unitaryGroup β ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hUh : Uᴴ = Vᵀ := by
      ext i j; simp [U, conjTranspose_apply, transpose_apply]
    rw [hUh, ← Matrix.transpose_mul, hVu, Matrix.transpose_one]
  refine ⟨U, hU, ?_⟩
  have htr : ∑ x : Dom, inner ℂ (φ x) (applyMat U (ψ x)) = (Vᴴ * M).trace := by
    have happly : ∀ (x : Dom) (b : β),
        (applyMat U (ψ x) : β → ℂ) b = ∑ c : β, Vᴴ c b * (ψ x : β → ℂ) c := fun x b => by
      change (U *ᵥ (ψ x : β → ℂ)) b = _
      simp [Matrix.mulVec, dotProduct, U]
    simp only [inner_eq_star_dotProduct_left, dotProduct, Pi.star_apply, happly,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, M, A, B, ampMat,
      Matrix.of_apply, Finset.mul_sum]
    calc ∑ x : Dom, ∑ b : β, ∑ c : β,
            star ((φ x : β → ℂ) b) * (Vᴴ c b * (ψ x : β → ℂ) c)
        = ∑ b : β, ∑ x : Dom, ∑ c : β,
            star ((φ x : β → ℂ) b) * (Vᴴ c b * (ψ x : β → ℂ) c) := Finset.sum_comm
      _ = ∑ b : β, ∑ c : β, ∑ x : Dom,
            star ((φ x : β → ℂ) b) * (Vᴴ c b * (ψ x : β → ℂ) c) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c : β, ∑ b : β, ∑ x : Dom,
            star ((φ x : β → ℂ) b) * (Vᴴ c b * (ψ x : β → ℂ) c) := Finset.sum_comm
      _ = ∑ c : β, ∑ b : β, ∑ x : Dom,
            Vᴴ c b * (star ((φ x : β → ℂ) b) * (ψ x : β → ℂ) c) := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun x _ => by ring
  have hVM : Vᴴ * M = CFC.sqrt (Mᴴ * M) := by
    conv_lhs => rw [hM]
    rw [← Matrix.mul_assoc, hVu, Matrix.one_mul]
  have hRpsd : (CFC.sqrt (Mᴴ * M)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have him : (CFC.sqrt (Mᴴ * M)).trace.im = 0 := by
    have hdiag : ∀ i : β, ((CFC.sqrt (Mᴴ * M)) i i).im = 0 := fun i => by
      have h := congrFun (congrFun hRpsd.isHermitian.eq i) i
      simp only [conjTranspose_apply, Complex.star_def] at h
      exact Complex.conj_eq_iff_im.mp h
    simp [Matrix.trace, Matrix.diag, hdiag]
  rw [htr, hVM, ← traceNorm_conjTranspose_mul_eq_rootFidelity A B]
  have hcomplex : (CFC.sqrt (Mᴴ * M)).trace = ((M.traceNorm : ℝ) : ℂ) :=
    Complex.ext rfl (by simpa using him)
  rw [hcomplex, Complex.norm_real, Real.norm_of_nonneg (Matrix.traceNorm_nonneg M)]

end PolarAndUhlmann

/-! ### Full input reading in `|ι|` queries -/

section FullInputRead

variable {Dom ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def bitKickbackH (i : ι) :
    Matrix (Option ι × (ι → Bool)) (Option ι × (ι → Bool)) ℂ :=
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  Matrix.of fun p q =>
    if p.2 = q.2 then
      if p.1 = none ∧ q.1 = none then c
      else if p.1 = none ∧ q.1 = some i then c
      else if p.1 = some i ∧ q.1 = none then c
      else if p.1 = some i ∧ q.1 = some i then -c
      else if p.1 = q.1 then 1 else 0
    else 0

private lemma bitKickbackH_mem_unitaryGroup (i : ι) :
    bitKickbackH i ∈ Matrix.unitaryGroup (Option ι × (ι → Bool)) ℂ := by
  have hc2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext p q
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rcases p with ⟨kp, bp⟩; rcases q with ⟨kq, bq⟩
  by_cases hbq : bp = bq
  · subst hbq
    rw [Finset.sum_comm, Finset.sum_eq_single bp]
    · have hne_other : ∀ k : Option ι, k ≠ none → k ≠ some i →
          ∀ r : Option ι, bitKickbackH i (k, bp) (r, bp) = if k = r then 1 else 0 :=
        fun k hkn hki r => by simp [bitKickbackH, hkn, hki]
      by_cases hp0 : kp = none
      · subst hp0
        by_cases hq0 : kq = none
        · subst hq0
          rw [Fintype.sum_option]
          have hi : ∑ j : ι,
              star (bitKickbackH i (some j, bp) (none, bp)) *
                bitKickbackH i (some j, bp) (none, bp) =
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
            rw [Finset.sum_eq_single i]
            · simp [bitKickbackH]
            · intro j _ hji; simp [bitKickbackH, hji]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
          rw [hi]
          simp only [bitKickbackH, Matrix.of_apply, ↓reduceIte, Complex.star_def,
            Complex.conj_ofReal, true_and]
          rw [hc2]; norm_num
        · by_cases hqi : kq = some i
          · subst hqi
            rw [Fintype.sum_option]
            have hi : ∑ j : ι,
                star (bitKickbackH i (some j, bp) (none, bp)) *
                  bitKickbackH i (some j, bp) (some i, bp) =
                -((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by
              rw [Finset.sum_eq_single i]
              · simp [bitKickbackH]
              · intro j _ hji; simp [bitKickbackH, hji]
              · intro hi; exact (hi (Finset.mem_univ i)).elim
            rw [hi]
            simp [bitKickbackH]
          · have hz : ∀ k : Option ι,
                star (bitKickbackH i (k, bp) (none, bp)) *
                  bitKickbackH i (k, bp) (kq, bp) = 0 := fun k => by
              by_cases hk0 : k = none
              · subst hk0; simp [bitKickbackH, hq0, hqi, Ne.symm hq0]
              · by_cases hki : k = some i
                · subst hki; simp [bitKickbackH, hq0, hqi, Ne.symm hqi]
                · simp [hne_other k hk0 hki, hk0]
            rw [Finset.sum_eq_zero fun k _ => hz k]
            simp [Ne.symm hq0]
      · by_cases hpi : kp = some i
        · subst hpi
          by_cases hq0 : kq = none
          · subst hq0
            rw [Fintype.sum_option]
            have hi : ∑ j : ι,
                star (bitKickbackH i (some j, bp) (some i, bp)) *
                  bitKickbackH i (some j, bp) (none, bp) =
                -((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by
              rw [Finset.sum_eq_single i]
              · simp [bitKickbackH]
              · intro j _ hji; simp [bitKickbackH, hji]
              · intro hi; exact (hi (Finset.mem_univ i)).elim
            rw [hi]
            simp [bitKickbackH]
          · by_cases hqi : kq = some i
            · subst hqi
              rw [Fintype.sum_option]
              have hi : ∑ j : ι,
                  star (bitKickbackH i (some j, bp) (some i, bp)) *
                    bitKickbackH i (some j, bp) (some i, bp) =
                  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
                rw [Finset.sum_eq_single i]
                · simp [bitKickbackH]
                · intro j _ hji; simp [bitKickbackH, hji]
                · intro hi; exact (hi (Finset.mem_univ i)).elim
              rw [hi]
              simp only [bitKickbackH, Matrix.of_apply, ↓reduceIte, Complex.star_def,
                Complex.conj_ofReal, and_true, reduceCtorEq, and_false]
              rw [hc2]; norm_num
            · have hz : ∀ k : Option ι,
                  star (bitKickbackH i (k, bp) (some i, bp)) *
                    bitKickbackH i (k, bp) (kq, bp) = 0 := fun k => by
                by_cases hk0 : k = none
                · subst hk0; simp [bitKickbackH, hq0, hqi, Ne.symm hq0]
                · by_cases hki : k = some i
                  · subst hki; simp [bitKickbackH, hq0, hqi, Ne.symm hqi]
                  · simp [hne_other k hk0 hki, hki]
              rw [Finset.sum_eq_zero fun k _ => hz k]
              simp [Ne.symm hqi]
        · rw [Finset.sum_eq_single kp]
          · rw [hne_other kp hp0 hpi kp, hne_other kp hp0 hpi kq]
            by_cases hpq : kp = kq <;> simp [hpq]
          · intro k _ hkkp
            by_cases hk0 : k = none
            · subst hk0; simp [bitKickbackH, hp0, hpi, Ne.symm hp0]
            · by_cases hki : k = some i
              · subst hki; simp [bitKickbackH, hp0, hpi, Ne.symm hpi]
              · simp [hne_other k hk0 hki, hkkp]
          · intro h; exact (h (Finset.mem_univ kp)).elim
    · intro b _ hbbp
      refine Finset.sum_eq_zero fun k _ => by simp [bitKickbackH, hbbp]
    · intro h; exact (h (Finset.mem_univ bp)).elim
  · have hne : (kp, bp) ≠ (kq, bq) := fun h => hbq (Prod.mk.inj h).2
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : b = bp
    · subst h1; simp [bitKickbackH, hbq]
    · simp [bitKickbackH, h1]

private def bitWritePerm (i : ι) : Equiv.Perm (Option ι × (ι → Bool)) where
  toFun := fun p =>
    if p.1 = some i ∧ p.2 i = false then (none, Function.update p.2 i true)
    else if p.1 = none ∧ p.2 i = true then (some i, Function.update p.2 i false)
    else p
  invFun := fun p =>
    if p.1 = some i ∧ p.2 i = false then (none, Function.update p.2 i true)
    else if p.1 = none ∧ p.2 i = true then (some i, Function.update p.2 i false)
    else p
  left_inv := fun ⟨k, b⟩ => by
    by_cases h1 : k = some i ∧ b i = false
    · rcases h1 with ⟨rfl, hb⟩
      have hupd : Function.update (Function.update b i true) i false = b := by
        ext j; by_cases hj : j = i <;> simp [hj, hb]
      simp [hb, hupd]
    · by_cases h2 : k = none ∧ b i = true
      · rcases h2 with ⟨rfl, hb⟩
        have hupd : Function.update (Function.update b i false) i true = b := by
          ext j; by_cases hj : j = i <;> simp [hj, hb]
        simp [hb, hupd]
      · simp [h1, h2]
  right_inv := fun ⟨k, b⟩ => by
    by_cases h1 : k = some i ∧ b i = false
    · rcases h1 with ⟨rfl, hb⟩
      have hupd : Function.update (Function.update b i true) i false = b := by
        ext j; by_cases hj : j = i <;> simp [hj, hb]
      simp [hb, hupd]
    · by_cases h2 : k = none ∧ b i = true
      · rcases h2 with ⟨rfl, hb⟩
        have hupd : Function.update (Function.update b i false) i true = b := by
          ext j; by_cases hj : j = i <;> simp [hj, hb]
        simp [hb, hupd]
      · simp [h1, h2]

private noncomputable def bitWriteMat (i : ι) :
    Matrix (Option ι × (ι → Bool)) (Option ι × (ι → Bool)) ℂ :=
  Matrix.of fun p q => if p = bitWritePerm i q then 1 else 0

private lemma bitWriteMat_mem_unitaryGroup (i : ι) :
    bitWriteMat i ∈ Matrix.unitaryGroup (Option ι × (ι → Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext p q
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, bitWriteMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (bitWritePerm i p)]
  · by_cases hpq : p = q
    · subst hpq; simp
    · have hne : bitWritePerm i p ≠ bitWritePerm i q := fun h => hpq ((bitWritePerm i).injective h)
      simp [hpq, hne]
  · intro r _ hr; simp [hr]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma applyMat_single_ofLp {γ : Type*} [Fintype γ] [DecidableEq γ]
    (M : Matrix γ γ ℂ) (a p : γ) :
    (applyMat M (EuclideanSpace.single a (1 : ℂ)) : γ → ℂ) p = M p a := by
  change (M *ᵥ (EuclideanSpace.single a (1 : ℂ) : γ → ℂ)) p = M p a
  simp [Matrix.mulVec, dotProduct]

private lemma one_bit_read_action (inp : Dom → ι → Bool) (i : ι) (x : Dom)
    (b : ι → Bool) (hb : b i = false) :
    applyMat (bitWriteMat i * bitKickbackH i *
        coherentOracleOn (α := ι → Bool) inp x * bitKickbackH i)
      (EuclideanSpace.single (none, b) (1 : ℂ)) =
      EuclideanSpace.single (none, Function.update b i (inp x i)) (1 : ℂ) := by
  have hc2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsingle : ∀ p q : Option ι × (ι → Bool),
      (EuclideanSpace.single p (1 : ℂ) : _ → ℂ) q = if q = p then 1 else 0 := fun p q => by
    simp [EuclideanSpace.single, PiLp.single_apply]
  have h1 : applyMat (bitKickbackH i * coherentOracleOn (α := ι → Bool) inp x * bitKickbackH i)
      (EuclideanSpace.single (none, b) (1 : ℂ)) =
      EuclideanSpace.single (if inp x i then some i else none, b) (1 : ℂ) := by
    apply (EuclideanSpace.equiv _ _).injective; ext p
    rcases p with ⟨kp, bp⟩
    change (applyMat (bitKickbackH i * coherentOracleOn (α := ι → Bool) inp x * bitKickbackH i)
        (EuclideanSpace.single (none, b) (1 : ℂ)) : _ → ℂ) (kp, bp) =
        (EuclideanSpace.single (if inp x i then some i else none, b) (1 : ℂ) : _ → ℂ) (kp, bp)
    rw [applyMat_single_ofLp, hsingle]
    have hLHS :
        (bitKickbackH i * coherentOracleOn (α := ι → Bool) inp x * bitKickbackH i)
          (kp, bp) (none, b) =
        ∑ r : Option ι × (ι → Bool),
          bitKickbackH i (kp, bp) r * oraclePhase inp x r.1 * bitKickbackH i r (none, b) := by
      simp [coherentOracleOn_apply, Matrix.mul_apply]
    rw [hLHS, Fintype.sum_prod_type]
    by_cases hbp : bp = b
    · rw [hbp]
      rw [Finset.sum_comm, Finset.sum_eq_single b]
      · rw [Fintype.sum_option]
        have hsumi : ∑ j : ι,
            bitKickbackH i (kp, b) (some j, b) * oraclePhase inp x (some j) *
              bitKickbackH i (some j, b) (none, b) =
            bitKickbackH i (kp, b) (some i, b) * oraclePhase inp x (some i) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
          rw [Finset.sum_eq_single i]
          · simp [bitKickbackH]
          · intro j _ hji; simp [bitKickbackH, hji]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [hsumi]
        by_cases hkp0 : kp = none
        · subst hkp0
          cases hx : inp x i
          · simpa [bitKickbackH, oraclePhase_none, oraclePhase_some, hx, ← Complex.ofReal_inv,
            hc2] using
              (by norm_num : (1 / 2 : ℂ) + 1 / 2 = 1)
          · simp [bitKickbackH, oraclePhase_none, oraclePhase_some, hx]
        · by_cases hkpi : kp = some i
          · subst hkpi
            cases hx : inp x i
            · simp [bitKickbackH, oraclePhase_none, oraclePhase_some, hx]
            · simpa [bitKickbackH, oraclePhase_none, oraclePhase_some, hx, ← Complex.ofReal_inv,
              hc2] using
                (by norm_num : (1 / 2 : ℂ) + 1 / 2 = 1)
          · simp [bitKickbackH, hkp0, hkpi]
            cases inp x i <;> simp [hkp0, hkpi]
      · intro b' _ hbb'
        refine Finset.sum_eq_zero fun k _ => by simp [bitKickbackH, hbb']
      · intro h; exact (h (Finset.mem_univ b)).elim
    · have hne : (kp, bp) ≠ (if inp x i then some i else none, b) := fun h => hbp (Prod.mk.inj h).2
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun b' _ => ?_
      by_cases hb' : bp = b'
      · subst hb'; simp [bitKickbackH, hbp]
      · simp [bitKickbackH, hb']
  rw [Matrix.mul_assoc, Matrix.mul_assoc, applyMat_mul, ← Matrix.mul_assoc, h1]
  apply (EuclideanSpace.equiv _ _).injective; ext p
  change (applyMat (bitWriteMat i)
      (EuclideanSpace.single (if inp x i then some i else none, b) (1 : ℂ)) : _ → ℂ) p =
      (EuclideanSpace.single (none, Function.update b i (inp x i)) (1 : ℂ) : _ → ℂ) p
  rw [applyMat_single_ofLp, hsingle]
  have hperm : bitWritePerm i (if inp x i then some i else none, b) =
      (none, Function.update b i (inp x i)) := by
    cases hx : inp x i
    · have hupd : Function.update b i false = b := by
        ext j; by_cases hj : j = i <;> simp [hj, hb]
      simp [bitWritePerm, hb, hupd]
    · simp [bitWritePerm, hb]
  simp only [bitWriteMat, Matrix.of_apply, hperm]

/-- If `inp : Dom → ι → Bool` is injective, the identity Gram matrix `1` can be generated in
`|ι|` queries (`Q(I) ≤ |ι|`). -/
theorem canConvert_allOnes_one_of_injective [DecidableEq Dom]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp) :
    CanConvert inp (allOnes Dom) (1 : Matrix Dom Dom ℂ) (Fintype.card ι) := by
  rw [canConvert_allOnes_iff]
  let n := Fintype.card ι
  let eι : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let b0 : ι → Bool := fun _ => false
  have hcard_pos : 0 < Fintype.card (ι → Bool) := Fintype.card_pos_iff.mpr ⟨b0⟩
  let d : ℕ := Fintype.card (ι → Bool) - 1
  have hcard_eq : Fintype.card (ι → Bool) = d + 1 := (Nat.sub_add_cancel hcard_pos).symm
  let e0 : (ι → Bool) ≃ Fin (d + 1) := (Fintype.equivFin (ι → Bool)).trans (finCongr hcard_eq)
  let e : (ι → Bool) ≃ Fin (d + 1) := e0.trans (Equiv.swap (e0 b0) 0)
  have heb0 : e b0 = 0 := by simp [e]
  let hstep : Fin n → QueryAlgorithm inp 1 d := fun k =>
    QueryAlgorithm.ofEquiv (inp := inp) e
      (fun t => if t.1 = 0 then bitKickbackH (eι k)
                else bitWriteMat (eι k) * bitKickbackH (eι k))
      (fun t => by
        split_ifs
        · exact bitKickbackH_mem_unitaryGroup (eι k)
        · exact Submonoid.mul_mem _ (bitWriteMat_mem_unitaryGroup (eι k))
            (bitKickbackH_mem_unitaryGroup (eι k)))
  have hstep_act : ∀ (k : Fin n) (x : Dom) (b : ι → Bool), b (eι k) = false →
      applyMat ((hstep k).totalUnitary x) (EuclideanSpace.single (none, e b) (1 : ℂ)) =
        EuclideanSpace.single (none, e (Function.update b (eι k) (inp x (eι k)))) (1 : ℂ) := by
    intro k x b hb
    let σ : Option ι × Fin (d + 1) ≃ Option ι × (ι → Bool) :=
      Equiv.prodCongr (Equiv.refl _) e.symm
    let Mstep : Matrix (Option ι × (ι → Bool)) (Option ι × (ι → Bool)) ℂ :=
      bitWriteMat (eι k) * bitKickbackH (eι k) *
        coherentOracleOn (α := ι → Bool) inp x * bitKickbackH (eι k)
    have hUeq : (hstep k).totalUnitary x = Mstep.submatrix σ σ := by
      have h := QueryAlgorithm.execUpTo_ofEquiv (inp := inp) e
        (fun t : Fin 2 => if t.1 = 0 then bitKickbackH (eι k)
                          else bitWriteMat (eι k) * bitKickbackH (eι k))
        (fun t => by
          split_ifs
          · exact bitKickbackH_mem_unitaryGroup (eι k)
          · exact Submonoid.mul_mem _ (bitWriteMat_mem_unitaryGroup (eι k))
              (bitKickbackH_mem_unitaryGroup (eι k)))
        x 1 le_rfl
      simpa [hstep, QueryAlgorithm.totalUnitary_def, QueryAlgorithm.execOn_zero,
        QueryAlgorithm.execOn_succ, σ, Mstep] using h
    have hact : applyMat Mstep (EuclideanSpace.single (none, b) (1 : ℂ)) =
        EuclideanSpace.single (none, Function.update b (eι k) (inp x (eι k))) (1 : ℂ) :=
      one_bit_read_action inp (eι k) x b hb
    apply (EuclideanSpace.equiv _ _).injective; ext p
    change (applyMat ((hstep k).totalUnitary x)
        (EuclideanSpace.single (none, e b) (1 : ℂ)) : _ → ℂ) p =
        (EuclideanSpace.single (none, e (Function.update b (eι k) (inp x (eι k)))) (1 : ℂ) :
          _ → ℂ) p
    rw [applyMat_single_ofLp, hUeq, Matrix.submatrix_apply]
    have hσb : σ (none, e b) = (none, b) := by simp [σ]
    rw [hσb, ← applyMat_single_ofLp Mstep (none, b) (σ p), hact]
    have hiff : σ p = (none, Function.update b (eι k) (inp x (eι k))) ↔
        p = (none, e (Function.update b (eι k) (inp x (eι k)))) := by
      constructor
      · intro h; have h' := congrArg σ.symm h; rw [Equiv.symm_apply_apply] at h'; simpa [σ] using h'
      · intro h; subst h; simp [σ]
    simp [EuclideanSpace.single, PiLp.single_apply, hiff]
  have hprefix : ∀ (m : ℕ) (hm : m ≤ n),
      ∃ alg : QueryAlgorithm inp m d, ∀ x : Dom,
        alg.finalState x = EuclideanSpace.single
          (none, e (fun i => if (eι.symm i).1 < m then inp x i else false)) (1 : ℂ) := by
    intro m; induction m with
    | zero =>
      intro _
      refine ⟨⟨fun _ => 1, fun _ => Submonoid.one_mem _⟩, fun x => ?_⟩
      simp only [QueryAlgorithm.finalState_def, QueryAlgorithm.stateAt_def,
        QueryAlgorithm.execUpTo_def, QueryAlgorithm.execOn_zero, applyMat_one,
        QueryAlgorithm.initVec_def, Nat.not_lt_zero, ↓reduceIte]
      have : (fun _ : ι => false) = b0 := rfl
      rw [this, heb0]
    | succ k ih =>
      intro hk
      obtain ⟨alg, halg⟩ := ih (Nat.le_of_succ_le hk)
      refine ⟨alg.compose (hstep ⟨k, hk⟩), fun x => ?_⟩
      simp only [QueryAlgorithm.finalState_def, QueryAlgorithm.stateAt_def]
      change applyMat ((alg.compose (hstep ⟨k, hk⟩)).totalUnitary x)
        (QueryAlgorithm.initVec ι d) = _
      rw [alg.totalUnitary_compose (hstep ⟨k, hk⟩) x, applyMat_mul]
      change applyMat ((hstep ⟨k, hk⟩).totalUnitary x) (alg.finalState x) = _
      rw [halg x]
      have hbfalse : (fun i : ι => if (eι.symm i).1 < k then inp x i else false) (eι ⟨k, hk⟩) =
          false := by simp
      rw [hstep_act ⟨k, hk⟩ x _ hbfalse]
      refine congrArg (fun b => EuclideanSpace.single (none, e b) (1 : ℂ)) (funext fun i => ?_)
      by_cases hi : i = eι ⟨k, hk⟩
      · subst hi; simp
      · have hne : (eι.symm i).1 ≠ k := fun h => hi (by
          have : eι.symm i = ⟨k, hk⟩ := Fin.ext h
          exact eι.symm_apply_eq.mp this)
        simp only [Function.update_of_ne hi]
        have hlt : (eι.symm i).1 < k + 1 ↔ (eι.symm i).1 < k := by omega
        simp [hlt]
  obtain ⟨alg, halg⟩ := hprefix n le_rfl
  refine ⟨d, alg, ?_⟩
  ext x y
  simp only [QueryAlgorithm.gramMat_def, QueryAlgorithm.gramMatAt_apply]
  change inner ℂ (alg.finalState x) (alg.finalState y) = (1 : Matrix Dom Dom ℂ) x y
  rw [halg x, halg y]
  have hfx : (fun i : ι => if (eι.symm i).1 < n then inp x i else false) = inp x := by
    ext i; simp [(eι.symm i).2]
  have hfy : (fun i : ι => if (eι.symm i).1 < n then inp y i else false) = inp y := by
    ext i; simp [(eι.symm i).2]
  rw [hfx, hfy, inner_eq_star_dotProduct_left, Matrix.one_apply]
  simp only [dotProduct, Pi.star_apply, EuclideanSpace.single, PiLp.single_apply]
  rw [Finset.sum_eq_single (none, e (inp x))]
  · by_cases hxy : x = y
    · subst hxy; simp
    · have hne : ((none : Option ι), e (inp x)) ≠ (none, e (inp y)) := fun h =>
        hxy (hinj (e.injective (Prod.mk.inj h).2))
      simp [hxy, hne]
  · intro p _ hp; simp [hp]
  · intro h; exact (h (Finset.mem_univ _)).elim

end FullInputRead

/-! ### Witness sets and valid Gram matrices (`lem:compactness-gmueps`) -/

section WitnessAndValidGram

variable {Dom Ω : Type*}

private lemma posSemidef_finset_sum {ι : Type*} (s : Finset ι)
    (M : ι → Matrix Dom Dom ℂ) (hM : ∀ i ∈ s, (M i).PosSemidef) :
    (∑ i ∈ s, M i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hM a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hM i (Finset.mem_insert_of_mem hi))

private lemma posSemidef_norm_sq_le_diag_mul [Finite Dom] {A : Matrix Dom Dom ℂ}
    (hA : A.PosSemidef) (i j : Dom) :
    ‖A i j‖ ^ 2 ≤ (A i i).re * (A j j).re := by
  classical
  let _ := Fintype.ofFinite Dom
  have hAi_im : (A i i).im = 0 := (Complex.nonneg_iff.mp (hA.diag_nonneg)).2.symm
  have hAj_im : (A j j).im = 0 := (Complex.nonneg_iff.mp (hA.diag_nonneg)).2.symm
  have hAi_re : 0 ≤ (A i i).re := (Complex.nonneg_iff.mp (hA.diag_nonneg)).1
  have hAj_re : 0 ≤ (A j j).re := (Complex.nonneg_iff.mp (hA.diag_nonneg)).1
  by_cases hij : i = j
  · subst hij
    have hnorm : ‖A i i‖ = (A i i).re := by
      have hre : A i i = ((A i i).re : ℂ) := Complex.ext rfl (by simpa using hAi_im)
      conv_lhs => rw [hre]
      rw [Complex.norm_real, Real.norm_of_nonneg hAi_re]
    rw [hnorm, sq]
  · set z : ℂ := A i j
    have hji : A j i = star z := by
      have h := congrFun (congrFun hA.isHermitian.eq j) i
      simpa [conjTranspose_apply, z] using h.symm
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * ‖z‖ ^ 2 * (A i i).re + 2 * t * ‖z‖ ^ 2 + (A j j).re := by
      intro t
      let v : Dom → ℂ := fun k =>
        (if k = i then (t : ℂ) * z else 0) + (if k = j then 1 else 0)
      have h0 : 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re :=
        (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v)).1
      have hv_eq : star v ⬝ᵥ (A *ᵥ v) =
          star ((t : ℂ) * z) * (A i i * ((t : ℂ) * z) + A i j) +
          (A j i * ((t : ℂ) * z) + A j j) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v]
        have hsum_inner : ∀ k : Dom,
            ∑ l : Dom, A k l * ((if l = i then (t : ℂ) * z else 0) + (if l = j then 1 else 0)) =
              A k i * ((t : ℂ) * z) + A k j := fun k => by
          simp [mul_add, Finset.sum_add_distrib, mul_ite, Finset.sum_ite_eq']
        simp_rw [hsum_inner]
        simp [add_mul, Finset.sum_add_distrib, ite_mul, Finset.sum_ite_eq', apply_ite star]
      have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hAi_c : A i i = ((A i i).re : ℂ) := Complex.ext rfl (by simpa using hAi_im)
      have hAj_c : A j j = ((A j j).re : ℂ) := Complex.ext rfl (by simpa using hAj_im)
      have hval : star v ⬝ᵥ (A *ᵥ v) =
          (((t ^ 2 * ‖z‖ ^ 2 * (A i i).re + 2 * t * ‖z‖ ^ 2 + (A j j).re : ℝ) : ℂ)) := by
        conv_lhs => rw [hv_eq, hji, hAi_c, hAj_c]
        have h1 : star ((t : ℂ) * z) = (t : ℂ) * star z := by
          simp [Complex.conj_ofReal]
        rw [h1]
        have h2 : (t : ℂ) * star z * (((A i i).re : ℂ) * ((t : ℂ) * z) + z) +
            (star z * ((t : ℂ) * z) + ((A j j).re : ℂ)) =
            (t : ℂ) ^ 2 * (star z * z) * ((A i i).re : ℂ) +
            2 * (t : ℂ) * (star z * z) + ((A j j).re : ℂ) := by ring
        rw [h2, hzz]
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      rw [hval, Complex.ofReal_re] at h0
      exact h0
    by_cases hpos : 0 < (A i i).re
    · have hq := hquad (-(A i i).re⁻¹)
      have hmul : 0 ≤ (A i i).re *
          ((-(A i i).re⁻¹) ^ 2 * ‖z‖ ^ 2 * (A i i).re +
            2 * (-(A i i).re⁻¹) * ‖z‖ ^ 2 + (A j j).re) :=
        mul_nonneg hAi_re hq
      have hne : (A i i).re ≠ 0 := ne_of_gt hpos
      have hsimp : (A i i).re *
          ((-(A i i).re⁻¹) ^ 2 * ‖z‖ ^ 2 * (A i i).re +
            2 * (-(A i i).re⁻¹) * ‖z‖ ^ 2 + (A j j).re) =
          (A i i).re * (A j j).re - ‖z‖ ^ 2 := by
        field_simp [hne]; ring
      linarith
    · have ha0 : (A i i).re = 0 := le_antisymm (not_lt.mp hpos) hAi_re
      by_cases hz : ‖z‖ = 0
      · rw [hz, ha0]; norm_num
      · have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero hz
        have hq := hquad (-((A j j).re + 1) / (2 * ‖z‖ ^ 2))
        rw [ha0] at hq
        have hne : ‖z‖ ^ 2 ≠ 0 := ne_of_gt hz2
        have hsimp : (-((A j j).re + 1) / (2 * ‖z‖ ^ 2)) ^ 2 * ‖z‖ ^ 2 * 0 +
            2 * (-((A j j).re + 1) / (2 * ‖z‖ ^ 2)) * ‖z‖ ^ 2 + (A j j).re = -1 := by
          field_simp [hne]; ring
        linarith

private lemma posSemidef_entry_eq_zero_of_diag_left [Finite Dom] {A : Matrix Dom Dom ℂ}
    (hA : A.PosSemidef) {i j : Dom} (hi : A i i = 0) : A i j = 0 := by
  have h := posSemidef_norm_sq_le_diag_mul hA i j
  rw [hi, Complex.zero_re, zero_mul] at h
  have h0 : ‖A i j‖ = 0 := by nlinarith [norm_nonneg (A i j), sq_nonneg ‖A i j‖]
  exact norm_eq_zero.mp h0

private lemma posSemidef_entry_eq_zero_of_diag_right [Finite Dom] {A : Matrix Dom Dom ℂ}
    (hA : A.PosSemidef) {i j : Dom} (hj : A j j = 0) : A i j = 0 := by
  have h := posSemidef_norm_sq_le_diag_mul hA i j
  rw [hj, Complex.zero_re, mul_zero] at h
  have h0 : ‖A i j‖ = 0 := by nlinarith [norm_nonneg (A i j), sq_nonneg ‖A i j‖]
  exact norm_eq_zero.mp h0

private lemma distProj_diag_of_nonneg {μ : Dom → ℝ} {x : Dom} (hx : 0 ≤ μ x) :
    distProj μ x x = ((μ x : ℝ) : ℂ) := by
  simp only [distProj_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt hx]

/-- Definition 3.2 (`def:witness-set`): the set `W_f^μ` of `μ`-witnesses for search problem
`f : Dom → Set Ω`. -/
@[expose] def witnessSet [Fintype Dom] [Fintype Ω]
    (f : Dom → Set Ω) (μ : Dom → ℝ) : Set (Matrix Dom Dom ℂ) :=
  {W | ∃ W' : Ω → Matrix Dom Dom ℂ,
    (∀ s : Ω, (W' s).PosSemidef) ∧
    (∀ (x : Dom) (s : Ω), s ∉ f x → W' s x x = 0) ∧
    ∑ s : Ω, W' s = W ∧
    (W ⊙ distProj μ).trace = 1}

/-- Support-restricted witness set `Ŵ_f^μ := W_f^μ ∩ {W : W ⊙ J_{supp(μ)} = W}`. -/
@[expose] noncomputable def suppWitnessSet [Fintype Dom] [Fintype Ω]
    (f : Dom → Set Ω) (μ : Dom → ℝ) : Set (Matrix Dom Dom ℂ) :=
  {W ∈ witnessSet f μ | W ⊙ subIndicator (distSupp μ) = W}

/-- Definition 3.3 (`def:valid-grams`): the set `G_ε^μ(f)` of `(ε, μ)`-target Gram matrices. -/
@[expose] def validGramSet [Fintype Dom] [DecidableEq Dom] [Fintype Ω]
    (f : Dom → Set Ω) (μ : Dom → ℝ) (ε : ℝ) : Set (Matrix Dom Dom ℂ) :=
  {Ψ | IsGramMatrix Ψ ∧
    ∃ W ∈ witnessSet f μ, Real.sqrt (1 - ε) ≤ rootFidelity (W ⊙ distProj μ) (Ψ ⊙ distProj μ)}

lemma witnessSet_posSemidef [Fintype Dom] [Fintype Ω] {f : Dom → Set Ω} {μ : Dom → ℝ}
    {W : Matrix Dom Dom ℂ} (hW : W ∈ witnessSet f μ) : W.PosSemidef := by
  rcases hW with ⟨W', hpsd, _, hsum, _⟩
  rw [← hsum]
  exact posSemidef_finset_sum Finset.univ W' fun s _ => hpsd s

lemma witnessSet_trace_distProj [Fintype Dom] [Fintype Ω] {f : Dom → Set Ω} {μ : Dom → ℝ}
    {W : Matrix Dom Dom ℂ} (hW : W ∈ witnessSet f μ) :
    (W ⊙ distProj μ).trace = 1 := by
  rcases hW with ⟨_, _, _, _, htr⟩; exact htr

lemma hadamard_subIndicator_distProj (M : Matrix Dom Dom ℂ) (μ : Dom → ℝ) :
    (M ⊙ subIndicator (distSupp μ)) ⊙ distProj μ = M ⊙ distProj μ := by
  classical
  ext x y
  simp only [Matrix.hadamard_apply, subIndicator_apply, distProj_apply, mem_distSupp]
  by_cases hx : 0 < μ x
  · by_cases hy : 0 < μ y
    · simp [hx, hy]
    · have hy0 : Real.sqrt (μ y) = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hy)
      simp [hx, hy, hy0]
  · have hx0 : Real.sqrt (μ x) = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hx)
    simp [hx, hx0]

/-- Restricting any `W ∈ W_f^μ` to `supp(μ)` lands in `Ŵ_f^μ`. -/
lemma hadamard_subIndicator_mem_suppWitnessSet [Fintype Dom] [Fintype Ω]
    {f : Dom → Set Ω} {μ : Dom → ℝ} {W : Matrix Dom Dom ℂ} (hW : W ∈ witnessSet f μ) :
    W ⊙ subIndicator (distSupp μ) ∈ suppWitnessSet f μ := by
  classical
  rcases hW with ⟨W', hpsd, hzero, hsum, htr⟩
  have hJpsd : (subIndicator (distSupp μ)).PosSemidef := subIndicator_posSemidef (distSupp μ)
  refine ⟨⟨fun s => W' s ⊙ subIndicator (distSupp μ), ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s; exact (hpsd s).hadamard hJpsd
  · intro x s hs; simp [Matrix.hadamard_apply, hzero x s hs]
  · ext x y
    simp only [Matrix.hadamard_apply, ← hsum, Matrix.sum_apply, Finset.sum_mul]
  · rw [hadamard_subIndicator_distProj]; exact htr
  · ext x y
    simp only [Matrix.hadamard_apply, subIndicator_apply]
    by_cases h : x ∈ distSupp μ ∧ y ∈ distSupp μ <;> simp [h]

/-- For a functional problem `f : Dom → Ω`, `W ∈ W_f^μ` iff `W ⪰ 0`, `W ⊙ Δ_f = 0`, and
`Tr(W ⊙ |μ⟩⟨μ|) = 1`. -/
theorem mem_witnessSet_func_iff [Fintype Dom] [Fintype Ω] [DecidableEq Ω]
    (f : Dom → Ω) (μ : Dom → ℝ) (W : Matrix Dom Dom ℂ) :
    W ∈ witnessSet (fun x => {f x}) μ ↔
      W.PosSemidef ∧ W ⊙ funcDisagreeMat f = 0 ∧ (W ⊙ distProj μ).trace = 1 := by
  constructor
  · intro hW
    refine ⟨witnessSet_posSemidef hW, ?_, witnessSet_trace_distProj hW⟩
    rcases hW with ⟨W', hpsd, hzero, hsum, _⟩
    ext x y
    simp only [Matrix.hadamard_apply, funcDisagreeMat_apply, Matrix.zero_apply]
    by_cases hxy : f x = f y
    · simp [hxy]
    · simp only [ne_eq, hxy, not_false_eq_true, ↓reduceIte, mul_one, ← hsum, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hsx : s = f x
      · subst hsx
        have hsy : f x ∉ ({f y} : Set Ω) := by simpa [Set.mem_singleton_iff] using hxy
        exact posSemidef_entry_eq_zero_of_diag_right (hpsd (f x)) (hzero y (f x) hsy)
      · have hsx' : s ∉ ({f x} : Set Ω) := by simpa [Set.mem_singleton_iff] using hsx
        exact posSemidef_entry_eq_zero_of_diag_left (hpsd s) (hzero x s hsx')
  · rintro ⟨hWpsd, hdis, htr⟩
    classical
    let W' : Ω → Matrix Dom Dom ℂ := fun s =>
      W ⊙ subIndicator {x : Dom | f x = s}
    refine ⟨W', ?_, ?_, ?_, htr⟩
    · intro s; exact hWpsd.hadamard (subIndicator_posSemidef _)
    · intro x s hs
      have hne : f x ≠ s := fun h => hs (by simp [h])
      simp [W', Matrix.hadamard_apply, subIndicator_apply, hne]
    · ext x y
      simp only [Matrix.sum_apply, W', Matrix.hadamard_apply, subIndicator_apply,
        Set.mem_ofPred_eq]
      by_cases hxy : f x = f y
      · rw [Finset.sum_eq_single (f x)]
        · simp [hxy]
        · intro s _ hs; simp [Ne.symm hs]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have h0 : W x y = 0 := by
          have h := congrFun (congrFun hdis x) y
          simpa [Matrix.hadamard_apply, funcDisagreeMat_apply, hxy] using h
        rw [h0]
        refine Finset.sum_eq_zero fun s _ => ?_
        have : ¬(f x = s ∧ f y = s) := fun ⟨h1, h2⟩ => hxy (h1.trans h2.symm)
        simp [this]

/-- If every `x ∈ supp(μ)` has a valid answer and `IsProbDist μ`, then `I_{supp(μ)} ∈ Ŵ_f^μ`. -/
lemma diagIndicator_mem_suppWitnessSet [Fintype Dom] [DecidableEq Dom] [Fintype Ω]
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ)
    (hnonempty : ∀ x ∈ distSupp μ, (f x).Nonempty) :
    diagIndicator (distSupp μ) ∈ suppWitnessSet f μ := by
  classical
  let sOf : Dom → Option Ω := fun x =>
    if hx : x ∈ distSupp μ then some (hnonempty x hx).choose else none
  let W' : Ω → Matrix Dom Dom ℂ := fun s =>
    Matrix.diagonal fun x => if sOf x = some s then (1 : ℂ) else 0
  refine ⟨⟨W', ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s; rw [Matrix.posSemidef_diagonal_iff]; intro x; split_ifs <;> simp
  · intro x s hs
    simp only [W', Matrix.diagonal_apply_eq]
    split_ifs with h
    · exfalso
      simp only [sOf] at h
      split_ifs at h with hx
      exact hs ((Option.some.inj h) ▸ (hnonempty x hx).choose_spec)
    · rfl
  · ext x y
    simp only [Matrix.sum_apply, W', Matrix.diagonal_apply, diagIndicator_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      by_cases hx : x ∈ distSupp μ
      · simp only [hx, ↓reduceIte]
        rw [Finset.sum_eq_single (hnonempty x hx).choose]
        · simp [sOf, hx]
        · intro s _ hs; simp [sOf, hx, Ne.symm hs]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [sOf, hx]
    · simp [hxy]
  · simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, diagIndicator_apply, ↓reduceIte]
    have hsum : (∑ x : Dom, (if x ∈ distSupp μ then (1 : ℂ) else 0) * distProj μ x x) =
        ((∑ x : Dom, μ x : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [distProj_diag_of_nonneg (hμ.1 x)]
      by_cases hx : 0 < μ x
      · simp [mem_distSupp, hx]
      · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ.1 x)
        simp [mem_distSupp, hx0]
    rw [hsum, hμ.2, Complex.ofReal_one]
  · ext x y
    simp only [Matrix.hadamard_apply, diagIndicator_apply, subIndicator_apply]
    by_cases hxy : x = y
    · subst hxy; by_cases hx : x ∈ distSupp μ <;> simp [hx]
    · simp [hxy]

/-- If every `x : Dom` has a valid answer and `IsProbDist μ`, then `1 ∈ W_f^μ`. -/
lemma one_mem_witnessSet [Fintype Dom] [DecidableEq Dom] [Fintype Ω]
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ) (hnonempty : ∀ x : Dom, (f x).Nonempty) :
    (1 : Matrix Dom Dom ℂ) ∈ witnessSet f μ := by
  classical
  let W' : Ω → Matrix Dom Dom ℂ := fun s =>
    Matrix.diagonal fun x => if (hnonempty x).choose = s then (1 : ℂ) else 0
  refine ⟨W', ?_, ?_, ?_, ?_⟩
  · intro s; rw [Matrix.posSemidef_diagonal_iff]; intro x; split_ifs <;> simp
  · intro x s hs
    simp only [W', Matrix.diagonal_apply_eq]
    split_ifs with h
    · exact (hs (h ▸ (hnonempty x).choose_spec)).elim
    · rfl
  · ext x y
    simp only [Matrix.sum_apply, W', Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (hnonempty x).choose]
      · simp
      · intro s _ hs; simp [Ne.symm hs]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hxy]
  · simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, Matrix.one_apply_eq, one_mul]
    have hsum : (∑ x : Dom, distProj μ x x) = ((∑ x : Dom, μ x : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun x _ => distProj_diag_of_nonneg (hμ.1 x)
    rw [hsum, hμ.2, Complex.ofReal_one]

/-- Lemma 3.4 (`lem:compactness-gmueps`), part 1: `W_f^μ` is convex. -/
theorem witnessSet_convex [Fintype Dom] [Fintype Ω] (f : Dom → Set Ω) (μ : Dom → ℝ) :
    Convex ℝ (witnessSet f μ) := by
  rintro W₁ ⟨W₁', hpsd1, hz1, hsum1, htr1⟩ W₂ ⟨W₂', hpsd2, hz2, hsum2, htr2⟩ a b ha hb hab
  refine ⟨fun s => a • W₁' s + b • W₂' s, ?_, ?_, ?_, ?_⟩
  · intro s
    have h1 : (a • W₁' s).PosSemidef := by
      have ha_c : (0 : ℂ) ≤ (a : ℂ) := Complex.nonneg_iff.mpr ⟨by simpa using ha, by simp⟩
      simpa [Complex.real_smul] using (hpsd1 s).smul ha_c
    have h2 : (b • W₂' s).PosSemidef := by
      have hb_c : (0 : ℂ) ≤ (b : ℂ) := Complex.nonneg_iff.mpr ⟨by simpa using hb, by simp⟩
      simpa [Complex.real_smul] using (hpsd2 s).smul hb_c
    exact h1.add h2
  · intro x s hs
    simp [hz1 x s hs, hz2 x s hs]
  · rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hsum1, hsum2]
  · have hdist : (a • W₁ + b • W₂) ⊙ distProj μ =
        a • (W₁ ⊙ distProj μ) + b • (W₂ ⊙ distProj μ) := by
      ext x y; simp [Matrix.hadamard_apply, Complex.real_smul]; ring
    rw [hdist, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr1, htr2]
    simp only [Complex.real_smul, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]

/-- Helper: entrywise bound `‖A i j‖ ≤ Tr(A).re` for PSD `A`. -/
private lemma norm_entry_le_trace_re [Fintype Dom] {A : Matrix Dom Dom ℂ} (hA : A.PosSemidef)
    (i j : Dom) : ‖A i j‖ ≤ A.trace.re := by
  have hdiag : ∀ k : Dom, 0 ≤ (A k k).re := fun k => (Complex.nonneg_iff.mp (hA.diag_nonneg)).1
  have h2 : ‖A i j‖ ^ 2 ≤ (A i i).re * (A j j).re := posSemidef_norm_sq_le_diag_mul hA i j
  have hi : (A i i).re ≤ A.trace.re := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    exact Finset.single_le_sum (fun k _ => hdiag k) (Finset.mem_univ i)
  have hj : (A j j).re ≤ A.trace.re := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    exact Finset.single_le_sum (fun k _ => hdiag k) (Finset.mem_univ j)
  have htr : 0 ≤ A.trace.re := le_trans (hdiag i) hi
  have hprod : (A i i).re * (A j j).re ≤ A.trace.re * A.trace.re :=
    mul_le_mul hi hj (hdiag j) htr
  nlinarith [norm_nonneg (A i j), sq_nonneg (‖A i j‖ - A.trace.re)]

/-- Helper: `PosSemidef` is closed in `Matrix Dom Dom ℂ`. -/
lemma isClosed_posSemidef [Finite Dom] : IsClosed {A : Matrix Dom Dom ℂ | A.PosSemidef} := by
  let _ := Fintype.ofFinite Dom
  have heq : {A : Matrix Dom Dom ℂ | A.PosSemidef} =
      ({A : Matrix Dom Dom ℂ | A.IsHermitian}) ∩
      ⋂ z : Dom → ℂ, {A : Matrix Dom Dom ℂ | 0 ≤ (star z ⬝ᵥ (A *ᵥ z)).re ∧
        (star z ⬝ᵥ (A *ᵥ z)).im = 0} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec, Complex.nonneg_iff, eq_comm]
  rw [heq]
  refine IsClosed.inter ?_ (isClosed_iInter fun z => ?_)
  · have hH : {A : Matrix Dom Dom ℂ | A.IsHermitian} =
        ⋂ i : Dom, ⋂ j : Dom, {A : Matrix Dom Dom ℂ | star (A j i) = A i j} := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h i j
        have h' := congrFun (congrFun h i) j
        simpa [conjTranspose_apply] using h'
      · intro h
        ext i j
        simpa [conjTranspose_apply] using h i j
    rw [hH]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    exact isClosed_eq (continuous_star.comp ((continuous_apply i).comp (continuous_apply j)))
      ((continuous_apply j).comp (continuous_apply i))
  · have hquad : Continuous fun A : Matrix Dom Dom ℂ => star z ⬝ᵥ (A *ᵥ z) := by
      simp only [dotProduct, Matrix.mulVec]
      exact continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_finsetSum _ fun j _ =>
          ((continuous_apply j : Continuous fun r : Dom → ℂ => r j).comp
            (continuous_apply i : Continuous fun A : Matrix Dom Dom ℂ => A i)).mul continuous_const)
    exact IsClosed.inter
      (isClosed_le continuous_const (Complex.continuous_re.comp hquad))
      (isClosed_eq (Complex.continuous_im.comp hquad) continuous_const)

/-- Lemma 3.4 (`lem:compactness-gmueps`), part 2: `W_f^μ` is closed. -/
theorem witnessSet_isClosed [Fintype Dom] [Fintype Ω] (f : Dom → Set Ω) (μ : Dom → ℝ) :
    IsClosed (witnessSet f μ) := by
  have : FirstCountableTopology (Matrix Dom Dom ℂ) :=
    inferInstanceAs (FirstCountableTopology (Dom → Dom → ℂ))
  have : FirstCountableTopology (Ω → Matrix Dom Dom ℂ) :=
    inferInstanceAs (FirstCountableTopology (Ω → Dom → Dom → ℂ))
  rw [← isSeqClosed_iff_isClosed]
  intro u W hu hlim
  choose W' hpsd hzero hsum htr using hu
  have htr_lim : Filter.Tendsto (fun n => (u n).trace.re) Filter.atTop (nhds W.trace.re) := by
    have htr_cont : Continuous fun A : Matrix Dom Dom ℂ => A.trace.re :=
      Complex.continuous_re.comp (continuous_finsetSum _ fun x _ =>
        (continuous_apply x).comp (continuous_apply x))
    exact (htr_cont.tendsto W).comp hlim
  obtain ⟨R, hR⟩ := htr_lim.bddAbove_range
  let B : Set (Ω → Matrix Dom Dom ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) R
  have hBcompact : IsCompact B :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_closedBall 0 R
  have hW'mem : ∀ n : ℕ, W' n ∈ B := by
    intro n s _ i _ j _
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hle1 : ‖W' n s i j‖ ≤ (W' n s).trace.re := norm_entry_le_trace_re (hpsd n s) i j
    have hle2 : (W' n s).trace.re ≤ (u n).trace.re := by
      rw [← hsum n, Matrix.trace_sum, Complex.re_sum]
      exact Finset.single_le_sum (f := fun t => (W' n t).trace.re) (fun t _ => by
        simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
        exact Finset.sum_nonneg fun x _ => (Complex.nonneg_iff.mp (hpsd n t).diag_nonneg).1)
        (Finset.mem_univ s)
    exact le_trans (le_trans hle1 hle2) (hR ⟨n, rfl⟩)
  obtain ⟨L, _, φ, hφmono, hφlim⟩ := hBcompact.tendsto_subseq hW'mem
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro s
    have hs : Filter.Tendsto (fun k => W' (φ k) s) Filter.atTop (nhds (L s)) :=
      (continuous_apply s).continuousAt.tendsto.comp hφlim
    exact isClosed_posSemidef.mem_of_tendsto hs (Filter.Eventually.of_forall fun k => hpsd (φ k) s)
  · intro x s hs
    have hcont : Continuous fun (M : Ω → Matrix Dom Dom ℂ) => M s x x :=
      ((continuous_apply x : Continuous fun r : Dom → ℂ => r x).comp
        ((continuous_apply x : Continuous fun A : Matrix Dom Dom ℂ => A x).comp
          (continuous_apply s)))
    have hxs : Filter.Tendsto (fun k => W' (φ k) s x x) Filter.atTop (nhds (L s x x)) :=
      (hcont.tendsto L).comp hφlim
    have hconst : Filter.Tendsto (fun k => W' (φ k) s x x) Filter.atTop (nhds 0) := by
      simp_rw [hzero _ x s hs]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hxs hconst
  · have hsum_lim : Filter.Tendsto (fun k => ∑ s : Ω, W' (φ k) s) Filter.atTop
        (nhds (∑ s : Ω, L s)) :=
      tendsto_finsetSum _ fun s _ => (continuous_apply s).continuousAt.tendsto.comp hφlim
    have hu_sub : Filter.Tendsto (fun k => u (φ k)) Filter.atTop (nhds W) :=
      hlim.comp hφmono.tendsto_atTop
    have heq : (fun k => ∑ s : Ω, W' (φ k) s) = fun k => u (φ k) := funext fun k => hsum (φ k)
    rw [heq] at hsum_lim
    exact tendsto_nhds_unique hsum_lim hu_sub
  · have htr_cont : Continuous fun A : Matrix Dom Dom ℂ => (A ⊙ distProj μ).trace :=
      continuous_finsetSum _ fun x _ =>
        ((continuous_apply x).comp (continuous_apply x)).mul continuous_const
    have h1 := (htr_cont.tendsto W).comp hlim
    have h2 : Filter.Tendsto (fun n => (u n ⊙ distProj μ).trace) Filter.atTop (nhds 1) := by
      simp_rw [htr]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2

/-- Lemma 3.4 (`lem:compactness-gmueps`), part 3: `Ŵ_f^μ` is convex and compact. -/
theorem suppWitnessSet_convex [Fintype Dom] [Fintype Ω] (f : Dom → Set Ω) (μ : Dom → ℝ) :
    Convex ℝ (suppWitnessSet f μ) := by
  classical
  have heq : suppWitnessSet f μ =
      witnessSet f μ ∩ {W : Matrix Dom Dom ℂ | W ⊙ subIndicator (distSupp μ) = W} := rfl
  rw [heq]
  refine (witnessSet_convex f μ).inter ?_
  rintro W₁ h₁ W₂ h₂ a b _ _ _
  ext x y
  simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  have h1xy := congrFun (congrFun h₁ x) y
  have h2xy := congrFun (congrFun h₂ x) y
  simp only [Matrix.hadamard_apply] at h1xy h2xy
  calc ((a : ℂ) * W₁ x y + (b : ℂ) * W₂ x y) * subIndicator (distSupp μ) x y
      = (a : ℂ) * (W₁ x y * subIndicator (distSupp μ) x y) +
        (b : ℂ) * (W₂ x y * subIndicator (distSupp μ) x y) := by ring
    _ = (a : ℂ) * W₁ x y + (b : ℂ) * W₂ x y := by rw [h1xy, h2xy]

theorem suppWitnessSet_isCompact [Fintype Dom] [Fintype Ω]
    (f : Dom → Set Ω) {μ : Dom → ℝ} (hμ : IsProbDist μ) :
    IsCompact (suppWitnessSet f μ) := by
  classical
  have hclosed : IsClosed (suppWitnessSet f μ) := by
    have heq : suppWitnessSet f μ =
        witnessSet f μ ∩ {W : Matrix Dom Dom ℂ | W ⊙ subIndicator (distSupp μ) = W} := rfl
    rw [heq]
    refine (witnessSet_isClosed f μ).inter ?_
    have hcont : Continuous fun W : Matrix Dom Dom ℂ => W ⊙ subIndicator (distSupp μ) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      exact ((continuous_apply j).comp (continuous_apply i)).mul continuous_const
    exact isClosed_eq hcont continuous_id
  let S : Finset Dom := Finset.univ.filter fun x => 0 < μ x
  have hmemS : ∀ x : Dom, x ∈ S ↔ x ∈ distSupp μ := fun x => by
    simp [S, mem_distSupp]
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∑ x : Dom, μ x = 0 := Finset.sum_eq_zero fun x _ => by
      have : x ∉ S := by simp [h]
      have hle : μ x ≤ 0 := not_lt.mp (by simpa [S] using this)
      exact le_antisymm hle (hμ.1 x)
    linarith [hμ.2]
  obtain ⟨x₀, hx₀mem, hx₀min⟩ := S.exists_min_image μ hS_ne
  have hm_pos : 0 < μ x₀ := by simpa [S] using hx₀mem
  let R : ℝ := (μ x₀)⁻¹
  let B : Set (Matrix Dom Dom ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) R
  have hBcompact : IsCompact B :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 R
  refine hBcompact.of_isClosed_subset hclosed fun W ⟨hW, hWsupp⟩ => ?_
  intro i _ j _
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hpsd := witnessSet_posSemidef hW
  have hle1 : ‖W i j‖ ≤ W.trace.re := norm_entry_le_trace_re hpsd i j
  have htr_le : W.trace.re ≤ R := by
    have hdiag_zero : ∀ x : Dom, x ∉ S → W x x = 0 := fun x hx => by
      have hx' : x ∉ distSupp μ := fun h => hx ((hmemS x).mpr h)
      have h := congrFun (congrFun hWsupp x) x
      simpa [Matrix.hadamard_apply, subIndicator_apply, hx'] using h.symm
    have htr1 : ∑ x ∈ S, μ x * (W x x).re = 1 := by
      have h := congrArg Complex.re (witnessSet_trace_distProj hW)
      simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, Complex.re_sum,
        Complex.one_re] at h
      have hre_term : ∀ x : Dom, (W x x * distProj μ x x).re = μ x * (W x x).re := fun x => by
        rw [distProj_diag_of_nonneg (hμ.1 x), Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
      simp_rw [hre_term] at h
      rw [← h, ← Finset.sum_subset (Finset.subset_univ S)]
      intro x _ hx; rw [hdiag_zero x hx]; simp
    have htr_eq : W.trace.re = ∑ x ∈ S, (W x x).re := by
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro x _ hx; rw [hdiag_zero x hx]; simp
    have hmul : μ x₀ * W.trace.re ≤ 1 := by
      rw [htr_eq, Finset.mul_sum, ← htr1]
      refine Finset.sum_le_sum fun x hx => ?_
      exact mul_le_mul_of_nonneg_right (hx₀min x hx)
        (Complex.nonneg_iff.mp hpsd.diag_nonneg).1
    exact (le_inv_mul_iff₀ hm_pos).mpr (by linarith) |>.trans_eq (mul_one _)
  exact le_trans hle1 htr_le

/-- `Ψ ∈ G_ε^μ(f)` iff `IsGramMatrix Ψ` and there is a support-restricted witness `W ∈ Ŵ_f^μ`
with `√(1 - ε) ≤ F(W ⊙ |μ⟩⟨μ|, Ψ ⊙ |μ⟩⟨μ|)`. -/
lemma mem_validGramSet_iff_supp [Fintype Dom] [DecidableEq Dom] [Fintype Ω]
    {f : Dom → Set Ω} {μ : Dom → ℝ} {ε : ℝ} {Ψ : Matrix Dom Dom ℂ} :
    Ψ ∈ validGramSet f μ ε ↔
      IsGramMatrix Ψ ∧ ∃ W ∈ suppWitnessSet f μ,
        Real.sqrt (1 - ε) ≤ rootFidelity (W ⊙ distProj μ) (Ψ ⊙ distProj μ) := by
  classical
  constructor
  · rintro ⟨hG, W, hW, hF⟩
    refine ⟨hG, W ⊙ subIndicator (distSupp μ), hadamard_subIndicator_mem_suppWitnessSet hW, ?_⟩
    rwa [hadamard_subIndicator_distProj]
  · rintro ⟨hG, W, hW, hF⟩
    exact ⟨hG, W, hW.1, hF⟩

/-- Lemma 3.4 (`lem:compactness-gmueps`), part 4: `G_ε^μ(f)` is convex and compact. -/
theorem validGramSet_convex [Fintype Dom] [DecidableEq Dom] [Fintype Ω]
    (f : Dom → Set Ω) {μ : Dom → ℝ} (_hμ : IsProbDist μ) (ε : ℝ) :
    Convex ℝ (validGramSet f μ ε) := by
  rintro Ψ₁ ⟨hG1, W₁, hW1, hF1⟩ Ψ₂ ⟨hG2, W₂, hW2, hF2⟩ a b ha hb hab
  have hμpsd : (distProj μ).PosSemidef := distProj_posSemidef μ
  refine ⟨?_, a • W₁ + b • W₂, witnessSet_convex f μ hW1 hW2 ha hb hab, ?_⟩
  · refine ⟨?_, fun x => ?_⟩
    · have h1 : (a • Ψ₁).PosSemidef := by
        have ha_c : (0 : ℂ) ≤ (a : ℂ) := Complex.nonneg_iff.mpr ⟨by simpa using ha, by simp⟩
        simpa [Complex.real_smul] using hG1.1.smul ha_c
      have h2 : (b • Ψ₂).PosSemidef := by
        have hb_c : (0 : ℂ) ≤ (b : ℂ) := Complex.nonneg_iff.mpr ⟨by simpa using hb, by simp⟩
        simpa [Complex.real_smul] using hG2.1.smul hb_c
      exact h1.add h2
    · simp only [Matrix.add_apply, Matrix.smul_apply, hG1.2 x, hG2.2 x, Complex.real_smul,
        mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
  · have hb_eq : b = 1 - a := by linarith
    have ha1 : a ≤ 1 := by linarith
    have hdW : (a • W₁ + b • W₂) ⊙ distProj μ =
        (a : ℂ) • (W₁ ⊙ distProj μ) + ((1 - a : ℝ) : ℂ) • (W₂ ⊙ distProj μ) := by
      ext x y; simp [Matrix.hadamard_apply, Complex.real_smul, hb_eq]; ring
    have hdΨ : (a • Ψ₁ + b • Ψ₂) ⊙ distProj μ =
        (a : ℂ) • (Ψ₁ ⊙ distProj μ) + ((1 - a : ℝ) : ℂ) • (Ψ₂ ⊙ distProj μ) := by
      ext x y; simp [Matrix.hadamard_apply, Complex.real_smul, hb_eq]; ring
    rw [hdW, hdΨ]
    have hconc := rootFidelity_joint_concave
      ((witnessSet_posSemidef hW1).hadamard hμpsd)
      ((witnessSet_posSemidef hW2).hadamard hμpsd)
      (hG1.1.hadamard hμpsd) (hG2.1.hadamard hμpsd) ha ha1
    have hlin : Real.sqrt (1 - ε) ≤
        a * rootFidelity (W₁ ⊙ distProj μ) (Ψ₁ ⊙ distProj μ) +
        (1 - a) * rootFidelity (W₂ ⊙ distProj μ) (Ψ₂ ⊙ distProj μ) := by
      calc Real.sqrt (1 - ε) = (a + (1 - a)) * Real.sqrt (1 - ε) := by ring
        _ = a * Real.sqrt (1 - ε) + (1 - a) * Real.sqrt (1 - ε) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hF1 ha)
            (mul_le_mul_of_nonneg_left hF2 (by linarith))
    exact le_trans hlin hconc

theorem validGramSet_isCompact [Fintype Dom] [DecidableEq Dom] [Fintype Ω]
    (f : Dom → Set Ω) {μ : Dom → ℝ} (hμ : IsProbDist μ) (ε : ℝ) :
    IsCompact (validGramSet f μ ε) := by
  have : FirstCountableTopology (Matrix Dom Dom ℂ) :=
    inferInstanceAs (FirstCountableTopology (Dom → Dom → ℂ))
  have hclosed : IsClosed (validGramSet f μ ε) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u Ψ hu hlim
    have hG_u : ∀ n, IsGramMatrix (u n) := fun n => (hu n).1
    have hG_Ψ : IsGramMatrix Ψ := by
      refine ⟨isClosed_posSemidef.mem_of_tendsto hlim
        (Filter.Eventually.of_forall fun n => (hG_u n).1), fun x => ?_⟩
      have h1 := (((continuous_apply x).comp (continuous_apply x)).tendsto Ψ).comp hlim
      have h2 : Filter.Tendsto (fun n => u n x x) Filter.atTop (nhds 1) := by
        simp_rw [fun n => (hG_u n).2 x]; exact tendsto_const_nhds
      exact tendsto_nhds_unique h1 h2
    have hsupp_ex : ∀ n, ∃ W ∈ suppWitnessSet f μ,
        Real.sqrt (1 - ε) ≤ rootFidelity (W ⊙ distProj μ) (u n ⊙ distProj μ) :=
      fun n => (mem_validGramSet_iff_supp.mp (hu n)).2
    choose W hW hF using hsupp_ex
    obtain ⟨W₀, hW₀, φ, hφmono, hφlim⟩ := (suppWitnessSet_isCompact f hμ).tendsto_subseq hW
    refine mem_validGramSet_iff_supp.mpr ⟨hG_Ψ, W₀, hW₀, ?_⟩
    have hhad : Continuous fun A : Matrix Dom Dom ℂ => A ⊙ distProj μ :=
      continuous_pi fun i => continuous_pi fun j =>
        ((continuous_apply j).comp (continuous_apply i)).mul continuous_const
    let g : ℕ → Matrix Dom Dom ℂ × Matrix Dom Dom ℂ :=
      fun k => (W (φ k) ⊙ distProj μ, u (φ k) ⊙ distProj μ)
    have hpair : Filter.Tendsto g Filter.atTop (nhds (W₀ ⊙ distProj μ, Ψ ⊙ distProj μ)) :=
      ((hhad.tendsto W₀).comp hφlim).prodMk_nhds
        ((hhad.tendsto Ψ).comp (hlim.comp hφmono.tendsto_atTop))
    have hμpsd : (distProj μ).PosSemidef := distProj_posSemidef μ
    have hmem_pair : ∀ k, g k ∈
        ({A : Matrix Dom Dom ℂ | A.PosSemidef} ×ˢ {B : Matrix Dom Dom ℂ | B.PosSemidef}) :=
      fun k => ⟨(witnessSet_posSemidef (hW (φ k)).1).hadamard hμpsd,
        (hG_u (φ k)).1.hadamard hμpsd⟩
    have hmem_lim : (W₀ ⊙ distProj μ, Ψ ⊙ distProj μ) ∈
        ({A : Matrix Dom Dom ℂ | A.PosSemidef} ×ˢ {B : Matrix Dom Dom ℂ | B.PosSemidef}) :=
      ⟨(witnessSet_posSemidef hW₀.1).hadamard hμpsd, hG_Ψ.1.hadamard hμpsd⟩
    have hg_within : Filter.Tendsto g Filter.atTop
        (nhdsWithin (W₀ ⊙ distProj μ, Ψ ⊙ distProj μ)
          ({A : Matrix Dom Dom ℂ | A.PosSemidef} ×ˢ {B : Matrix Dom Dom ℂ | B.PosSemidef})) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g hpair
        (Filter.Eventually.of_forall hmem_pair)
    have hFlim : Filter.Tendsto
        (fun k => rootFidelity (g k).1 (g k).2)
        Filter.atTop (nhds (rootFidelity (W₀ ⊙ distProj μ) (Ψ ⊙ distProj μ))) :=
      (continuousOn_rootFidelity (W₀ ⊙ distProj μ, Ψ ⊙ distProj μ) hmem_lim).tendsto.comp hg_within
    exact ge_of_tendsto' hFlim fun k => hF (φ k)
  let B : Set (Matrix Dom Dom ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) (Fintype.card Dom : ℝ)
  have hBcompact : IsCompact B :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 _
  refine hBcompact.of_isClosed_subset hclosed fun Ψ hΨ => ?_
  intro i _ j _
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hle := norm_entry_le_trace_re hΨ.1.1 i j
  have htr : Ψ.trace.re = (Fintype.card Dom : ℝ) := by
    simp [Matrix.trace, Matrix.diag, hΨ.1.2]
  rwa [htr] at hle

end WitnessAndValidGram

end Papers.arxiv_2610_06835
