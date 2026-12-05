module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Weinberg, Narayanan Rengaswamy,
   "Stabilizers for Compiling Logical Circuits under Hardware Constraints", arXiv:2604.25042
   (v1), https://arxiv.org/abs/2604.25042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2604_25042.FourTwoTwoCode
public import Papers.arxiv_2604_25042.LeastSquaresCompilation

import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Connectivity-Graph Compilation Examples on the `[[4, 2, 2]]` Code

Hardware-constrained Hamiltonian compilation examples on the `[[4, 2, 2]]` code from Section 4
(`sec:Example`, Sections 4.1--4.2) of Weinberg and Rengaswamy (`arXiv:2604.25042v1`), proved under
standard Lean axioms:
* `Papers.arxiv_2604_25042.H_naive_CNOT`,
  `Papers.arxiv_2604_25042.H_naive_CNOT_eq_twelve_pauli`, `Papers.arxiv_2604_25042.H_SWAP_24`,
  `Papers.arxiv_2604_25042.D_SWAP_24`, `Papers.arxiv_2604_25042.H_SWAP_24_block_decomp`,
  `Papers.arxiv_2604_25042.exp_H_SWAP_24_codespace_action`.
* `Papers.arxiv_2604_25042.graphAccessibleSubalgebra`,
  `Papers.arxiv_2604_25042.toyConnectivityGraph`,
  `Papers.arxiv_2604_25042.cycle4ConnectivityGraph`.
* `Papers.arxiv_2604_25042.H_naive_CNOT_not_mem_toyAccessible`,
  `Papers.arxiv_2604_25042.toyAccessible_inf_stabilizerSubalgebra_eq_bot`,
  `Papers.arxiv_2604_25042.toy_projectionMinimizer_eq_D_SWAP_24`,
  `Papers.arxiv_2604_25042.toy_compiledHamiltonian_eq_H_SWAP_24`.
* `Papers.arxiv_2604_25042.H_naive_CNOT_mem_cycle4Accessible`,
  `Papers.arxiv_2604_25042.cycle4_compiledHamiltonian_eq_H_naive_CNOT`,
  `Papers.arxiv_2604_25042.exists_inaccessible_stabilizer_cycle4`,
  `Papers.arxiv_2604_25042.pauli4Support`, `Papers.arxiv_2604_25042.H_alt_CNOT`,
  `Papers.arxiv_2604_25042.cycle4_compiledHamiltonian_not_sparsest`.

## Source correspondence & errata

`main.tex` (`arXiv:2604.25042v1`), Section 4, Figures 1--2, Eq. (50),
lines 798--929. Source discrepancies: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2604_25042

open scoped InnerProductSpace Kronecker Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 1: Naive CNOT Expansion, SWAP Hamiltonian, and Code-Basis Block Decomposition -/

private lemma reindex_mul {m p : Type*} [Fintype m] [Fintype p] (e : m ≃ p) (M N : Matrix m m ℂ) :
    (M.reindex e e) * (N.reindex e e) = (M * N).reindex e e := by
  classical simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
private lemma reindex_smul {m p : Type*} (e : m ≃ p) (c : ℂ) (M : Matrix m m ℂ) :
    (c • M).reindex e e = c • M.reindex e e := by ext i j; rfl
private lemma reindex_add {m p : Type*} (e : m ≃ p) (M N : Matrix m m ℂ) :
    (M + N).reindex e e = M.reindex e e + N.reindex e e := by ext i j; rfl
private lemma reindex_neg {m p : Type*} (e : m ≃ p) (M : Matrix m m ℂ) :
    (-M).reindex e e = -M.reindex e e := by ext i j; rfl
private lemma neg_kronecker {m n : Type*} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext i j; simp
private lemma kronecker_neg {m n : Type*} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by ext i j; simp
private lemma canonicalKEquiv_inl (i : Fin (2 ^ 2)) :
    canonicalKEquiv 4 2 (by decide) (Sum.inl i) = (i, 0) := by
  apply (tensorEquiv 4 2 (by decide)).injective
  have h1 := canonicalKPerm_apply_inl 4 2 (by decide) i
  rwa [canonicalKPerm_def, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply] at h1
private lemma canonicalKEquiv_inr_snd_ne_zero (m : Fin (2 ^ 4 - 2 ^ 2)) :
    (canonicalKEquiv 4 2 (by decide) (Sum.inr m)).2 ≠ 0 := fun h0 ↦ by
  have heq : canonicalKEquiv 4 2 (by decide) (Sum.inr m) =
      canonicalKEquiv 4 2 (by decide)
        (Sum.inl (canonicalKEquiv 4 2 (by decide) (Sum.inr m)).1) := by
    rw [canonicalKEquiv_inl]; exact Prod.ext rfl h0
  exact Sum.inr_ne_inl ((canonicalKEquiv 4 2 (by decide)).injective heq)
private lemma K_422_mul_conjTranspose : K_422 * K_422ᴴ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff.mp K_422_mem_unitaryGroup
private lemma K_422_conjTranspose_mul : K_422ᴴ * K_422 = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff'.mp K_422_mem_unitaryGroup
private lemma K_422_conjTranspose_mul_reindex_mul_K_422
    (M : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) :
    K_422ᴴ * (M.reindex (tensorEquiv 4 2 (by decide)) (tensorEquiv 4 2 (by decide))) * K_422 =
      (M.reindex (canonicalKEquiv 4 2 (by decide)).symm
        (canonicalKEquiv 4 2 (by decide)).symm).reindex
        (directSumEquiv 4 2 (by decide)) (directSumEquiv 4 2 (by decide)) := by
  let eT := tensorEquiv 4 2 (by decide); let eD := directSumEquiv 4 2 (by decide)
  let πK := canonicalKPerm 4 2 (by decide)
  ext r₁ r₂; obtain ⟨s₁, rfl⟩ := eD.surjective r₁; obtain ⟨s₂, rfl⟩ := eD.surjective r₂
  conv_rhs => simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have h2 : (K_422ᴴ * M.reindex eT eT) (eD s₁) (πK (eD s₂)) =
      (M.reindex eT eT) (πK (eD s₁)) (πK (eD s₂)) := by
    rw [Matrix.mul_apply]; refine (Finset.sum_eq_single (πK (eD s₁))
      (fun y _ hy ↦ by simp [K_422_def, canonicalK_apply, πK, hy])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [K_422_def, canonicalK_apply, πK])
  rw [Matrix.mul_apply]; refine (Finset.sum_eq_single (πK (eD s₂))
    (fun x _ hx ↦ by simp [K_422_def, canonicalK_apply, πK, hx])
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  have hp : ∀ s, πK (eD s) = eT (canonicalKEquiv 4 2 (by decide) s) :=
    fun s ↦ by simp [πK, eD, eT, canonicalKPerm_def]
  rw [h2]; simp [K_422_def, canonicalK_apply, πK, hp, eD]
private lemma K_422_conj_directSum_zero (A : Matrix (Fin 4) (Fin 4) ℂ) :
    K_422 * directSumMatrix (by decide : 2 ≤ 4) A 0 * K_422ᴴ =
      ((1 / 4 : ℂ) • (A ⊗ₖ (pauli2 0 0 + pauli2 0 3 + pauli2 3 0 + pauli2 3 3))).reindex
        (tensorEquiv 4 2 (by decide)) (tensorEquiv 4 2 (by decide)) := by
  have hproj : (1 / 4 : ℂ) • (pauli2 0 0 + pauli2 0 3 + pauli2 3 0 + pauli2 3 3) =
      Matrix.single 0 0 (1 : ℂ) := by
    ext j₁ j₂; (fin_cases j₁ <;> fin_cases j₂ <;> simp [pauli2_apply]); norm_num
  rw [← Matrix.kronecker_smul, hproj]
  let M : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ := A ⊗ₖ Matrix.single 0 0 (1 : ℂ)
  set N := M.reindex (tensorEquiv 4 2 (by decide)) (tensorEquiv 4 2 (by decide))
  have hinner : directSumMatrix (by decide : 2 ≤ 4) A 0 = K_422ᴴ * N * K_422 := by
    rw [K_422_conjTranspose_mul_reindex_mul_K_422, directSumMatrix_def]
    congr 1; ext s₁ s₂; rcases s₁ with i₁ | m₁ <;> rcases s₂ with i₂ | m₂
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm]; rw [canonicalKEquiv_inl, canonicalKEquiv_inl]; simp [M]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm]
      rw [canonicalKEquiv_inl]; simp [M, (canonicalKEquiv_inr_snd_ne_zero m₂).symm]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm]
      rw [canonicalKEquiv_inl]; simp [M, (canonicalKEquiv_inr_snd_ne_zero m₁).symm]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm]; simp [M, (canonicalKEquiv_inr_snd_ne_zero m₁).symm]
  rw [hinner]
  calc K_422 * (K_422ᴴ * N * K_422) * K_422ᴴ = (K_422 * K_422ᴴ) * N * (K_422 * K_422ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = N := by rw [K_422_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]
private lemma C_422_conj_mul (A B : Matrix (Fin 16) (Fin 16) ℂ) :
    C_422 * (A * B) * C_422ᴴ = (C_422 * A * C_422ᴴ) * (C_422 * B * C_422ᴴ) := by
  calc C_422 * (A * B) * C_422ᴴ = C_422 * A * (C_422ᴴ * C_422) * B * C_422ᴴ := by
        rw [C_422_conjTranspose_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (C_422 * A * C_422ᴴ) * (C_422 * B * C_422ᴴ) := by simp only [Matrix.mul_assoc]
private lemma C422_conj_prod {A₁ B₁ A₂ B₂ : Matrix (Fin 16) (Fin 16) ℂ}
    (h₁ : C_422 * A₁ * C_422ᴴ = B₁) (h₂ : C_422 * A₂ * C_422ᴴ = B₂) :
    C_422 * (A₁ * A₂) * C_422ᴴ = B₁ * B₂ := by rw [C_422_conj_mul, h₁, h₂]
private lemma C_422_conjTranspose_conj_of_conj (A B : Matrix (Fin 16) (Fin 16) ℂ)
    (h : C_422 * A * C_422ᴴ = B) : C_422ᴴ * B * C_422 = A := by
  calc C_422ᴴ * B * C_422 = (C_422ᴴ * C_422) * A * (C_422ᴴ * C_422) := by
        rw [← h]; simp only [Matrix.mul_assoc]
    _ = A := by rw [C_422_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
/-- Naive physical Hamiltonian `H_{CNOT_{1→2}} = C K (H_logical ⊕ 0_{12}) Kᴴ Cᴴ` on
`[[4, 2, 2]]`. -/
def H_naive_CNOT : Matrix (Fin 16) (Fin 16) ℂ :=
  naivePhysicalHamiltonian (by decide : 2 ≤ 4) C_422 K_422 H_logical_CNOT
/-- Definitional formula for `H_naive_CNOT`. -/
theorem H_naive_CNOT_def :
    H_naive_CNOT = naivePhysicalHamiltonian (by decide : 2 ≤ 4) C_422 K_422 H_logical_CNOT := by rfl
/-- `H_naive_CNOT` belongs to `su(16)`. -/
theorem H_naive_CNOT_mem_su : H_naive_CNOT ∈ LieAlgebra.Unitary.su (Fin 16) :=
  naivePhysicalHamiltonian_mem_su (by decide : 2 ≤ 4) C_422_mem_unitaryGroup K_422_mem_unitaryGroup
    H_logical_CNOT_mem_su
private lemma C_422_conj_3003 : C_422 * pauli4 3 0 0 3 * C_422ᴴ = pauli4 0 3 0 3 := by
  have hz0 := C_422_conj_pauliZ4_0; rw [pauliZ4_def, singlePauli4_zero] at hz0
  have hz3 := C_422_conj_pauliZ4_3; rw [pauliZ4_def, singlePauli4_three] at hz3
  simpa [pauli4_mul] using C422_conj_prod hz0 hz3
private lemma C_422_conj_3103 : C_422 * pauli4 3 1 0 3 * C_422ᴴ = -pauli4 0 2 0 2 := by
  have hx1 := C_422_conj_pauliX4_1; rw [pauliX4_def, singlePauli4_one] at hx1
  simpa [pauli4_mul] using C422_conj_prod C_422_conj_3003 hx1
/-- Exact 12-Pauli-term expansion of `H_naive_CNOT` on the `[[4, 2, 2]]` code. -/
theorem H_naive_CNOT_eq_twelve_pauli :
    H_naive_CNOT = (Complex.I * Real.pi / 16) •
      (-pauli4 0 1 0 1 - pauli4 0 2 0 2 - pauli4 0 3 0 3 + pauli4 1 0 1 0 -
        pauli4 1 2 1 2 - pauli4 1 3 1 3 + pauli4 2 0 2 0 - pauli4 2 1 2 1 -
        pauli4 2 3 2 3 - pauli4 3 0 3 0 + pauli4 3 1 3 1 + pauli4 3 2 3 2) := by
  have hK : K_422 * directSumMatrix (by decide : 2 ≤ 4) H_logical_CNOT 0 * K_422ᴴ =
      (Complex.I * Real.pi / 16) •
        (-pauli4 0 1 0 0 - pauli4 0 1 0 3 - pauli4 0 1 3 0 - pauli4 0 1 3 3 -
         pauli4 3 0 0 0 - pauli4 3 0 0 3 - pauli4 3 0 3 0 - pauli4 3 0 3 3 +
         pauli4 3 1 0 0 + pauli4 3 1 0 3 + pauli4 3 1 3 0 + pauli4 3 1 3 3) := by
    rw [K_422_conj_directSum_zero, H_logical_CNOT_def, Matrix.smul_kronecker, smul_smul,
      show (1 / 4 : ℂ) * (Complex.I * Real.pi / 4) = Complex.I * Real.pi / 16 by ring,
      reindex_smul]; congr 1
    simp only [sub_eq_add_neg, Matrix.add_kronecker, Matrix.kronecker_add, neg_kronecker,
      reindex_add, reindex_neg]; simp_rw [← pauli4_eq_pauli2_kronecker]; abel
  have h1 := C_422_conj_pauliX4_1; rw [pauliX4_def, singlePauli4_one] at h1
  have h2 := C_422_conj_pauliZ4_0; rw [pauliZ4_def, singlePauli4_zero] at h2
  have h3 := C_422_conj_pauliZ4_2; rw [pauliZ4_def, singlePauli4_two] at h3
  have h4 := C_422_conj_pauliZ4_3; rw [pauliZ4_def, singlePauli4_three] at h4
  have h0103 : C_422 * pauli4 0 1 0 3 * C_422ᴴ = -pauli4 3 2 3 2 := by
    simpa [pauli4_mul] using C422_conj_prod h1 h4
  have h0130 : C_422 * pauli4 0 1 3 0 * C_422ᴴ = -pauli4 1 0 1 0 := by
    simpa [pauli4_mul] using C422_conj_prod h1 h3
  have h0133 : C_422 * pauli4 0 1 3 3 * C_422ᴴ = pauli4 2 3 2 3 := by
    simpa [pauli4_mul] using C422_conj_prod h0103 h3
  have h3030 : C_422 * pauli4 3 0 3 0 * C_422ᴴ = pauli4 2 1 2 1 := by
    simpa [pauli4_mul] using C422_conj_prod h2 h3
  have h3033 : C_422 * pauli4 3 0 3 3 * C_422ᴴ = pauli4 1 2 1 2 := by
    simpa [pauli4_mul] using C422_conj_prod C_422_conj_3003 h3
  have h3100 : C_422 * pauli4 3 1 0 0 * C_422ᴴ = pauli4 3 1 3 1 := by
    simpa [pauli4_mul] using C422_conj_prod h2 h1
  have h3130 : C_422 * pauli4 3 1 3 0 * C_422ᴴ = pauli4 2 0 2 0 := by
    simpa [pauli4_mul] using C422_conj_prod h3030 h1
  have h3133 : C_422 * pauli4 3 1 3 3 * C_422ᴴ = -pauli4 1 3 1 3 := by
    simpa [pauli4_mul] using C422_conj_prod h3033 h1
  rw [H_naive_CNOT_def, naivePhysicalHamiltonian_def, Matrix.mul_assoc C_422 K_422,
    Matrix.mul_assoc C_422 (K_422 * _), hK, Matrix.mul_smul, Matrix.smul_mul]; congr 1
  simp only [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul]
  rw [h1, h2, h0103, h0130, h0133, C_422_conj_3003, h3030, h3033, h3100, C_422_conj_3103,
    h3130, h3133]; simp only [neg_neg]; abel
/-- SWAP Hamiltonian `-(i π / 4)(X₂ X₄ + Y₂ Y₄ + Z₂ Z₄)` on physical qubits 2 and 4 (`1` & `3`). -/
def H_SWAP_24 : Matrix (Fin 16) (Fin 16) ℂ :=
  -(Complex.I * Real.pi / 4) •
    (pauliX4 1 * pauliX4 3 + pauliY4 1 * pauliY4 3 + pauliZ4 1 * pauliZ4 3)
/-- Definitional formula for `H_SWAP_24`. -/
theorem H_SWAP_24_def : H_SWAP_24 = -(Complex.I * Real.pi / 4) •
    (pauliX4 1 * pauliX4 3 + pauliY4 1 * pauliY4 3 + pauliZ4 1 * pauliZ4 3) := by rfl
private lemma H_SWAP_24_eq_pauliPair4 :
    H_SWAP_24 = -(Real.pi / 4 : ℝ) • (pauliPair4 1 1 3 + pauliPair4 2 1 3 + pauliPair4 3 1 3) := by
  have hsc : -(Complex.I * (Real.pi : ℂ) / 4) = algebraMap ℝ ℂ (-(Real.pi / 4)) * Complex.I := by
    change -(Complex.I * (Real.pi : ℂ) / 4) = ((-(Real.pi / 4 : ℝ) : ℝ) : ℂ) * Complex.I
    push_cast; ring
  rw [H_SWAP_24_def, pauliX4_def, pauliX4_def, pauliY4_def, pauliY4_def, pauliZ4_def, pauliZ4_def,
    pauliPair4_def, pauliPair4_def, pauliPair4_def, ← smul_add, ← smul_add, hsc,
    ← smul_smul, IsScalarTower.algebraMap_smul]
/-- `H_SWAP_24` belongs to `su(16)`. -/
theorem H_SWAP_24_mem_su : H_SWAP_24 ∈ LieAlgebra.Unitary.su (Fin 16) := by
  rw [H_SWAP_24_eq_pauliPair4]
  exact (LieAlgebra.Unitary.su (Fin 16)).smul_mem _ ((LieAlgebra.Unitary.su (Fin 16)).add_mem
    ((LieAlgebra.Unitary.su (Fin 16)).add_mem (pauliPair4_mem_su (by decide) (by decide))
      (pauliPair4_mem_su (by decide) (by decide))) (pauliPair4_mem_su (by decide) (by decide)))
private def H_anc1_CNOT : Matrix (Fin 4) (Fin 4) ℂ :=
  (Complex.I * Real.pi / 4) • (-pauli2 0 1 + pauli2 3 0 - pauli2 3 1)
/-- Explicit `12 × 12` complement block `D_{SWAP 2↔4} ∈ su(12)` in the `K_{4, 2}` code basis. -/
def D_SWAP_24 : Matrix (Fin 12) (Fin 12) ℂ :=
  Matrix.of fun m₁ m₂ ↦
    let p₁ := canonicalKEquiv 4 2 (by decide) (Sum.inr m₁)
    let p₂ := canonicalKEquiv 4 2 (by decide) (Sum.inr m₂)
    if p₁.2 = p₂.2 then if p₁.2 = 2 then H_logical_CNOT p₁.1 p₂.1 else H_anc1_CNOT p₁.1 p₂.1 else 0
/-- `D_SWAP_24` is nonzero. -/
theorem D_SWAP_24_ne_zero : D_SWAP_24 ≠ 0 := fun h ↦ by
  obtain ⟨s | m, hs⟩ := (canonicalKEquiv 4 2 (by decide)).surjective (0, 1)
  · rw [canonicalKEquiv_inl] at hs; exact absurd (Prod.mk.inj hs).2 (by decide)
  · have hmm := congrFun (congrFun h m) m
    simp only [D_SWAP_24, Matrix.of_apply, hs, ite_true, Fin.reduceEq, ite_false, Matrix.zero_apply,
      H_anc1_CNOT, pauli2_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.neg_apply, smul_eq_mul] at hmm
    simp [Complex.I_ne_zero, Real.pi_ne_zero] at hmm
private lemma C_422_conj_pauliPair4_1_13 :
    C_422ᴴ * pauliPair4 1 1 3 * C_422 = Complex.I • pauli4 0 1 0 0 := by
  have hx1 := C_422_conj_pauliX4_1; rw [pauliX4_def, singlePauli4_one] at hx1
  exact C_422_conjTranspose_conj_of_conj _ _ (by
    rw [Matrix.mul_smul, Matrix.smul_mul, hx1, pauliPair4_def, singlePauli4_one,
      singlePauli4_three, pauli4_mul]; simp)
private lemma C_422_conj_pauliPair4_2_13 :
    C_422ᴴ * pauliPair4 2 1 3 * C_422 = (-Complex.I) • pauli4 3 1 0 3 :=
  C_422_conjTranspose_conj_of_conj _ _ (by
    rw [Matrix.mul_smul, Matrix.smul_mul, C_422_conj_3103, smul_neg, neg_smul, neg_neg,
      pauliPair4_def, singlePauli4_one, singlePauli4_three, pauli4_mul]; simp)
private lemma C_422_conj_pauliPair4_3_13 :
    C_422ᴴ * pauliPair4 3 1 3 * C_422 = Complex.I • pauli4 3 0 0 3 :=
  C_422_conjTranspose_conj_of_conj _ _ (by
    rw [Matrix.mul_smul, Matrix.smul_mul, C_422_conj_3003, pauliPair4_def, singlePauli4_one,
      singlePauli4_three, pauli4_mul]; simp)
private lemma C_422_conjTranspose_conj_H_SWAP_24 :
    C_422ᴴ * H_SWAP_24 * C_422 =
      (H_logical_CNOT ⊗ₖ (Matrix.single (0 : Fin 4) (0 : Fin 4) 1 +
          Matrix.single (2 : Fin 4) (2 : Fin 4) 1) +
        H_anc1_CNOT ⊗ₖ (Matrix.single (1 : Fin 4) (1 : Fin 4) 1 +
          Matrix.single (3 : Fin 4) (3 : Fin 4) 1)).reindex
        (tensorEquiv 4 2 (by decide)) (tensorEquiv 4 2 (by decide)) := by
  have h_inv : C_422ᴴ * H_SWAP_24 * C_422 =
      (Complex.I * Real.pi / 4) • (-pauli4 0 1 0 0 + pauli4 3 1 0 3 - pauli4 3 0 0 3) := by
    rw [H_SWAP_24_eq_pauliPair4, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_add, Matrix.add_mul, C_422_conj_pauliPair4_1_13,
      C_422_conj_pauliPair4_2_13, C_422_conj_pauliPair4_3_13]
    ext i j; simp [Complex.real_smul]; ring
  have hp0 : Matrix.single (0 : Fin 4) (0 : Fin 4) (1 : ℂ) + Matrix.single 2 2 1 =
      (1 / 2 : ℂ) • (pauli2 0 0 + pauli2 0 3) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli2_apply] <;> norm_num
  have hp1 : Matrix.single (1 : Fin 4) (1 : Fin 4) (1 : ℂ) + Matrix.single 3 3 1 =
      (1 / 2 : ℂ) • (pauli2 0 0 - pauli2 0 3) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli2_apply] <;> norm_num
  rw [h_inv, hp0, hp1, Matrix.kronecker_smul, Matrix.kronecker_smul, H_logical_CNOT_def,
    H_anc1_CNOT, Matrix.smul_kronecker, Matrix.smul_kronecker, smul_smul, smul_smul, ← smul_add,
    reindex_smul, show (1 / 2 : ℂ) * (Complex.I * Real.pi / 4) = Complex.I * Real.pi / 8 by ring,
    show Complex.I * Real.pi / 4 = (Complex.I * Real.pi / 8) * 2 by ring, ← smul_smul]
  congr 1; simp only [sub_eq_add_neg, Matrix.add_kronecker, Matrix.kronecker_add, neg_kronecker,
    kronecker_neg, reindex_add, reindex_neg]
  simp_rw [← pauli4_eq_pauli2_kronecker]; rw [two_smul]; abel
/-- Block decomposition of `H_SWAP_24` in the `C_422 * K_422` basis:
`Kᴴ Cᴴ H_{SWAP 2↔4} C K = H_logical ⊕ D_{SWAP 2↔4}`. -/
theorem H_SWAP_24_block_decomp :
    K_422ᴴ * C_422ᴴ * H_SWAP_24 * C_422 * K_422 =
      directSumMatrix (by decide : 2 ≤ 4) H_logical_CNOT D_SWAP_24 := by
  have hassoc : K_422ᴴ * C_422ᴴ * H_SWAP_24 * C_422 * K_422 =
      K_422ᴴ * (C_422ᴴ * H_SWAP_24 * C_422) * K_422 := by simp only [Matrix.mul_assoc]
  rw [hassoc, C_422_conjTranspose_conj_H_SWAP_24,
    K_422_conjTranspose_mul_reindex_mul_K_422, directSumMatrix_def]
  congr 1; ext s₁ s₂; rcases s₁ with i₁ | m₁ <;> rcases s₂ with i₂ | m₂
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm]; rw [canonicalKEquiv_inl, canonicalKEquiv_inl]; simp
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm]; rw [canonicalKEquiv_inl]; simp [(canonicalKEquiv_inr_snd_ne_zero m₂).symm]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm]; rw [canonicalKEquiv_inl]; simp [(canonicalKEquiv_inr_snd_ne_zero m₁).symm]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, D_SWAP_24, Matrix.of_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Matrix.single_apply, Fin.ext_iff]
    set p₁ := canonicalKEquiv 4 2 (by decide) (Sum.inr m₁)
    set p₂ := canonicalKEquiv 4 2 (by decide) (Sum.inr m₂)
    have h0 : (p₁.2 : ℕ) ≠ 0 := fun h ↦ canonicalKEquiv_inr_snd_ne_zero m₁ (Fin.ext h)
    have hlt : (p₁.2 : ℕ) < 4 := p₁.2.isLt
    by_cases hp12 : (p₁.2 : ℕ) = (p₂.2 : ℕ)
    · rw [← hp12]
      rcases (by omega : (p₁.2 : ℕ) = 1 ∨ (p₁.2 : ℕ) = 2 ∨ (p₁.2 : ℕ) = 3) with h1 | h2 | h3 <;>
        [rw [h1]; rw [h2]; rw [h3]] <;> simp
    · simp [hp12, show ∀ c : ℕ, ¬(c = (p₁.2 : ℕ) ∧ c = (p₂.2 : ℕ)) from
        fun _ ⟨a, b⟩ ↦ hp12 (a.symm.trans b)]
private lemma H_SWAP_24_eq_conj_block :
    H_SWAP_24 = C_422 * K_422 *
      directSumMatrix (by decide : 2 ≤ 4) H_logical_CNOT D_SWAP_24 * K_422ᴴ * C_422ᴴ := by
  have hCK : (C_422 * K_422) * (C_422 * K_422)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp
      (Submonoid.mul_mem _ C_422_mem_unitaryGroup K_422_mem_unitaryGroup)
  calc H_SWAP_24
      = ((C_422 * K_422) * (C_422 * K_422)ᴴ) * H_SWAP_24 *
          ((C_422 * K_422) * (C_422 * K_422)ᴴ) := by rw [hCK, Matrix.one_mul, Matrix.mul_one]
    _ = (C_422 * K_422) * (K_422ᴴ * C_422ᴴ * H_SWAP_24 * C_422 * K_422) * (C_422 * K_422)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [H_SWAP_24_block_decomp]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
/-- `D_SWAP_24` belongs to `su(12)`. -/
theorem D_SWAP_24_mem_su : D_SWAP_24 ∈ LieAlgebra.Unitary.su (Fin 12) :=
  (stabilizer_equivalence_of_same_logical_block (hk := (by decide : 2 ≤ 4)) C_422_mem_unitaryGroup
    K_422_mem_unitaryGroup H_logical_CNOT_mem_su H_SWAP_24_mem_su H_SWAP_24_eq_conj_block).1
/-- `H_SWAP_24` differs from `H_naive_CNOT` by the stabilizer embedding of `D_SWAP_24`. -/
theorem H_SWAP_24_sub_H_naive_CNOT_eq :
    H_SWAP_24 - H_naive_CNOT = stabilizerEmbed (by decide : 2 ≤ 4) C_422 K_422 D_SWAP_24 := by
  have heq := (stabilizer_equivalence_of_same_logical_block (hk := (by decide : 2 ≤ 4))
    C_422_mem_unitaryGroup K_422_mem_unitaryGroup H_logical_CNOT_mem_su H_SWAP_24_mem_su
    H_SWAP_24_eq_conj_block).2
  rw [← H_naive_CNOT_def] at heq; exact sub_eq_of_eq_add' heq
/-- `H_SWAP_24 - H_naive_CNOT` lies in the stabilizer Lie subalgebra of the `[[4, 2, 2]]` code. -/
theorem H_SWAP_24_sub_H_naive_CNOT_mem_stabilizerSubalgebra :
    H_SWAP_24 - H_naive_CNOT ∈ stabilizerSubalgebra (by decide : 2 ≤ 4) C_422 K_422
      C_422_mem_unitaryGroup K_422_mem_unitaryGroup :=
  (mem_stabilizerSubalgebra_iff _ _ _ _ _ _).mpr
    ⟨D_SWAP_24, D_SWAP_24_mem_su, H_SWAP_24_sub_H_naive_CNOT_eq.symm⟩
/-- `H_SWAP_24` is strictly distinct from the naive implementation `H_naive_CNOT`. -/
theorem H_SWAP_24_ne_H_naive_CNOT : H_SWAP_24 ≠ H_naive_CNOT := fun h ↦
  D_SWAP_24_ne_zero (stabilizerEmbed_injective (by decide : 2 ≤ 4) C_422_mem_unitaryGroup
    K_422_mem_unitaryGroup (by rw [← H_SWAP_24_sub_H_naive_CNOT_eq, h, sub_self,
      stabilizerEmbed_zero]))
/-- Exponentiating `H_SWAP_24` implements the logical CNOT gate (up to global phase `e^{-iπ/4}`)
on every encoded state `C_422 (|ψ⟩ ⊗ |00⟩)` of the `[[4, 2, 2]]` code. -/
theorem exp_H_SWAP_24_codespace_action (ψ : Fin 4 → ℂ) :
    NormedSpace.exp H_SWAP_24 *ᵥ (C_422 *ᵥ ketAncillaZero (by decide : 2 ≤ 4) ψ) =
      C_422 *ᵥ ketAncillaZero (by decide : 2 ≤ 4)
        (Complex.exp (-Complex.I * Real.pi / 4) • (CNOT_2q *ᵥ ψ)) := by
  have heq := (stabilizer_equivalence_of_same_logical_block (hk := (by decide : 2 ≤ 4))
    C_422_mem_unitaryGroup K_422_mem_unitaryGroup H_logical_CNOT_mem_su H_SWAP_24_mem_su
    H_SWAP_24_eq_conj_block).2
  have hsuff := (stabilizer_equivalence_sufficient (hk := (by decide : 2 ≤ 4))
    C_422_mem_unitaryGroup K_422_isCodeBasisIsometry H_logical_CNOT_mem_su D_SWAP_24_mem_su heq).2 ψ
  rw [hsuff, naive_implementation_correct (hk := (by decide : 2 ≤ 4)) C_422_mem_unitaryGroup
    K_422_isCodeBasisIsometry, exp_H_logical_CNOT, Matrix.smul_mulVec]

/-! ### Section 2: `SimpleGraph (Fin 4)` Connectivity-Graph Lie Subalgebras -/

/-- Accessible real Lie subalgebra `ℋ_G ≤ su(16)` generated by two-site skew-Hermitian Pauli
operators `i P^a_p P^a_q` (`a ≠ 0`) along adjacent qubit pairs `G.Adj p q` of `G`. -/
def graphAccessibleSubalgebra (G : SimpleGraph (Fin 4)) :
    LieSubalgebra ℝ (Matrix (Fin 16) (Fin 16) ℂ) :=
  LieSubalgebra.lieSpan ℝ (Matrix (Fin 16) (Fin 16) ℂ)
    { M | ∃ (a p q : Fin 4), a ≠ 0 ∧ G.Adj p q ∧ M = pauliPair4 a p q }
/-- Definitional formula for `graphAccessibleSubalgebra`. -/
theorem graphAccessibleSubalgebra_def (G : SimpleGraph (Fin 4)) :
    graphAccessibleSubalgebra G = LieSubalgebra.lieSpan ℝ (Matrix (Fin 16) (Fin 16) ℂ)
      { M | ∃ (a p q : Fin 4), a ≠ 0 ∧ G.Adj p q ∧ M = pauliPair4 a p q } := by rfl
/-- Generator membership in `graphAccessibleSubalgebra G` for `G.Adj p q` and `a ≠ 0`. -/
theorem pauliPair4_mem_graphAccessibleSubalgebra {G : SimpleGraph (Fin 4)} {a p q : Fin 4}
    (ha : a ≠ 0) (hadj : G.Adj p q) : pauliPair4 a p q ∈ graphAccessibleSubalgebra G :=
  LieSubalgebra.subset_lieSpan ⟨a, p, q, ha, hadj, rfl⟩
/-- Every connectivity-graph accessible Lie subalgebra is contained in `su(16)`. -/
theorem graphAccessibleSubalgebra_le_su (G : SimpleGraph (Fin 4)) :
    graphAccessibleSubalgebra G ≤ LieAlgebra.Unitary.su (Fin 16) := by
  rw [graphAccessibleSubalgebra_def, LieSubalgebra.lieSpan_le]
  rintro M ⟨a, p, q, ha, hadj, rfl⟩; exact pauliPair4_mem_su ha (G.ne_of_adj hadj)
/-- Toy connectivity graph on 4 qubits with single edge `{1, 3}` (connecting physical qubits 2 and
4). -/
def toyConnectivityGraph : SimpleGraph (Fin 4) where
  Adj p q := (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1)
  symm := ⟨by intro p q; fin_cases p <;> fin_cases q <;> decide⟩
  loopless := ⟨by intro p; fin_cases p <;> decide⟩
/-- Adjacency characterization for `toyConnectivityGraph`. -/
@[simp] theorem toyConnectivityGraph_adj (p q : Fin 4) :
    toyConnectivityGraph.Adj p q ↔ (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) := by rfl
/-- 4-cycle connectivity graph on 4 qubits with edges `{0, 2}`, `{1, 3}`, `{0, 1}`, and `{2, 3}`. -/
def cycle4ConnectivityGraph : SimpleGraph (Fin 4) where
  Adj p q :=
    (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) ∨
    (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)
  symm := ⟨by intro p q; fin_cases p <;> fin_cases q <;> decide⟩
  loopless := ⟨by intro p; fin_cases p <;> decide⟩
/-- Adjacency characterization for `cycle4ConnectivityGraph`. -/
@[simp] theorem cycle4ConnectivityGraph_adj (p q : Fin 4) :
    cycle4ConnectivityGraph.Adj p q ↔
      (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) ∨
      (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) := by rfl

/-! ### Section 3: Section 4.1 Toy Connectivity Graph and Exact Moore--Penrose Recovery -/

/-- `H_SWAP_24` belongs to the accessible Lie subalgebra of `toyConnectivityGraph`. -/
theorem H_SWAP_24_mem_toyAccessible :
    H_SWAP_24 ∈ graphAccessibleSubalgebra toyConnectivityGraph := by
  let ℋ := graphAccessibleSubalgebra toyConnectivityGraph
  have hgen : ∀ a : Fin 4, a ≠ 0 → pauliPair4 a 1 3 ∈ ℋ :=
    fun a ha ↦ pauliPair4_mem_graphAccessibleSubalgebra ha (Or.inl ⟨rfl, rfl⟩)
  rw [H_SWAP_24_eq_pauliPair4]
  exact ℋ.smul_mem _ (ℋ.add_mem (ℋ.add_mem (hgen 1 (by decide)) (hgen 2 (by decide)))
    (hgen 3 (by decide)))

private def centralizerLieSubalgebra (P : Matrix (Fin 16) (Fin 16) ℂ) :
    LieSubalgebra ℝ (Matrix (Fin 16) (Fin 16) ℂ) where
  carrier := { M | M * P = P * M }
  zero_mem' := by simp
  add_mem' := fun {A B} hA hB ↦ by
    change (A + B) * P = P * (A + B); rw [Matrix.add_mul, Matrix.mul_add, hA, hB]
  smul_mem' := fun r {A} hA ↦ by
    change (r • A) * P = P * (r • A); rw [Matrix.smul_mul, Matrix.mul_smul, hA]
  lie_mem' := fun {A B} hA hB ↦ by
    change (A * B - B * A) * P = P * (A * B - B * A)
    have hA' : A * P = P * A := hA; have hB' : B * P = P * B := hB
    calc (A * B - B * A) * P = A * (B * P) - B * (A * P) := by
          simp only [Matrix.sub_mul, Matrix.mul_assoc]
      _ = P * (A * B - B * A) := by
          rw [hB', hA', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA', hB',
            Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_sub]

/-- `H_naive_CNOT` does not belong to the accessible Lie subalgebra of `toyConnectivityGraph`. -/
theorem H_naive_CNOT_not_mem_toyAccessible :
    H_naive_CNOT ∉ graphAccessibleSubalgebra toyConnectivityGraph := by
  let Z0 : Matrix (Fin 16) (Fin 16) ℂ := pauli4 3 0 0 0
  have hle : graphAccessibleSubalgebra toyConnectivityGraph ≤ centralizerLieSubalgebra Z0 := by
    rw [graphAccessibleSubalgebra_def, LieSubalgebra.lieSpan_le]
    rintro M ⟨a, p, q, _, hadj, rfl⟩; change pauliPair4 a p q * Z0 = Z0 * pauliPair4 a p q
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Z0, pauliPair4_def, pauli4_mul]
  intro hmem; have hcomm : H_naive_CNOT * Z0 = Z0 * H_naive_CNOT := hle hmem
  let X13 : Matrix (Fin 16) (Fin 16) ℂ := pauli4 1 0 1 0
  have hZ0_sq : Z0 * Z0 = 1 := pauli4_mul_self 3 0 0 0
  have hZ0_herm : Z0ᴴ = Z0 := pauli4_conjTranspose 3 0 0 0
  have hanti : Z0 * X13 * Z0 = -X13 := by
    dsimp only [Z0, X13]; rw [pauli4_mul, Matrix.smul_mul, pauli4_mul, smul_smul]; simp
  have hhs_zero : hsInner X13 H_naive_CNOT = 0 := by
    have h1 : hsInner X13 H_naive_CNOT = hsInner (Z0 * X13 * Z0) (Z0 * H_naive_CNOT * Z0) := by
      simp only [hsInner_def, Matrix.conjTranspose_mul, hZ0_herm, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm Z0]; simp only [Matrix.mul_assoc, hZ0_sq, Matrix.mul_one]
      rw [← Matrix.mul_assoc Z0 Z0, hZ0_sq, Matrix.one_mul]
    rw [hanti, show Z0 * H_naive_CNOT * Z0 = H_naive_CNOT by
      rw [← hcomm, Matrix.mul_assoc, hZ0_sq, Matrix.mul_one],
      hsInner_def, hsInner_def, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg] at h1
    rw [hsInner_def]
    exact (mul_eq_zero.mp (by rw [two_mul]; linear_combination h1)).resolve_left two_ne_zero
  have hhs_val : hsInner X13 H_naive_CNOT = Complex.I * Real.pi := by
    rw [H_naive_CNOT_eq_twelve_pauli, hsInner_def, Matrix.mul_smul, Matrix.trace_smul]
    simp only [X13, sub_eq_add_neg, Matrix.mul_add, Matrix.mul_neg, Matrix.trace_add,
      Matrix.trace_neg, pauli4_hs_orthogonality]; norm_num [smul_eq_mul]
  exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (hhs_val ▸ hhs_zero)
/-- `H_logical_CNOT` is not naively accessible under `toyConnectivityGraph`. -/
theorem not_isNaivelyAccessible_toy_CNOT :
    ¬ IsNaivelyAccessible (by decide : 2 ≤ 4) C_422 K_422
      (graphAccessibleSubalgebra toyConnectivityGraph) ⟨H_logical_CNOT, H_logical_CNOT_mem_su⟩ := by
  rw [isNaivelyAccessible_iff, ← H_naive_CNOT_def]; exact H_naive_CNOT_not_mem_toyAccessible
private lemma pauliPair4_13_comm (a b : Fin 4) : ⁅pauliPair4 a 1 3, pauliPair4 b 1 3⁆ = 0 := by
  change pauliPair4 a 1 3 * pauliPair4 b 1 3 - pauliPair4 b 1 3 * pauliPair4 a 1 3 = 0
  rw [pauliPair4_def, pauliPair4_def, singlePauli4_one, singlePauli4_three]
  fin_cases a <;> fin_cases b <;> simp [pauli4_mul, smul_smul]

/-- The accessible Lie subalgebra of `toyConnectivityGraph` is the 3-dimensional abelian real
subspace spanned by `{pauliPair4 1 1 3, pauliPair4 2 1 3, pauliPair4 3 1 3}`. -/
theorem toyAccessibleSubalgebra_toSubmodule_eq_span :
    (graphAccessibleSubalgebra toyConnectivityGraph).toSubmodule =
      Submodule.span ℝ {pauliPair4 1 1 3, pauliPair4 2 1 3, pauliPair4 3 1 3} := by
  let S : Set (Matrix (Fin 16) (Fin 16) ℂ) := {pauliPair4 1 1 3, pauliPair4 2 1 3, pauliPair4 3 1 3}
  let W : Submodule ℝ (Matrix (Fin 16) (Fin 16) ℂ) := Submodule.span ℝ S
  have hS_comm : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ = 0 := by
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;> exact pauliPair4_13_comm _ _
  have hW_comm : ∀ A ∈ W, ∀ B ∈ W, ⁅A, B⁆ = 0 := fun A hA ↦
    Submodule.span_induction
      (fun x hx B hB ↦ Submodule.span_induction (fun y hy ↦ hS_comm x hx y hy) (lie_zero x)
        (fun _ _ _ _ hy hz ↦ by rw [lie_add, hy, hz, add_zero])
        (fun r _ _ hy ↦ by rw [lie_smul, hy, smul_zero]) hB)
      (fun B _ ↦ zero_lie B) (fun _ _ _ _ hx hy B hB ↦ by rw [add_lie, hx B hB, hy B hB, add_zero])
      (fun r _ _ hx B hB ↦ by rw [smul_lie, hx B hB, smul_zero]) hA
  let L_W : LieSubalgebra ℝ (Matrix (Fin 16) (Fin 16) ℂ) :=
    { W with lie_mem' := fun {A B} hA hB ↦ by rw [hW_comm A hA B hB]; exact W.zero_mem }
  refine le_antisymm ?_ ?_
  · change graphAccessibleSubalgebra toyConnectivityGraph ≤ L_W
    rw [graphAccessibleSubalgebra_def, LieSubalgebra.lieSpan_le]
    rintro M ⟨a, p, q, ha, hadj, rfl⟩
    have hpq : pauliPair4 a p q = pauliPair4 a 1 3 := by
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact pauliPair4_symm a 3 1]
    rw [hpq]; apply Submodule.subset_span; fin_cases a
    · exact absurd rfl ha
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rw [Submodule.span_le]; rintro M (rfl | rfl | rfl) <;>
      exact pauliPair4_mem_graphAccessibleSubalgebra (by decide) (Or.inl ⟨rfl, rfl⟩)

/-- The toy accessible subalgebra intersects the `[[4, 2, 2]]` stabilizer subalgebra trivially:
`ℋ_toy ∩ su(C⊥) = {0}`. -/
theorem toyAccessible_inf_stabilizerSubalgebra_eq_bot :
    (graphAccessibleSubalgebra toyConnectivityGraph).toSubmodule ⊓
      (stabilizerSubalgebra (by decide : 2 ≤ 4) C_422 K_422
        C_422_mem_unitaryGroup K_422_mem_unitaryGroup).toSubmodule = ⊥ := by
  rw [Submodule.eq_bot_iff]; rintro X ⟨hX_toy, hX_stab⟩
  rw [toyAccessibleSubalgebra_toSubmodule_eq_span, SetLike.mem_coe] at hX_toy
  rcases Submodule.mem_span_insert.mp hX_toy with ⟨r₁, z₁, hz₁, rfl⟩
  rcases Submodule.mem_span_insert.mp hz₁ with ⟨r₂, z₂, hz₂, rfl⟩
  rcases Submodule.mem_span_singleton.mp hz₂ with ⟨r₃, rfl⟩; rw [← add_assoc] at hX_stab ⊢
  obtain ⟨S, -, hS_eq⟩ := (mem_stabilizerSubalgebra_iff (by decide : 2 ≤ 4) C_422 K_422
    C_422_mem_unitaryGroup K_422_mem_unitaryGroup _).mp hX_stab
  let Y : Matrix (Fin 16) (Fin 16) ℂ := r₁ • (Complex.I • pauli4 0 1 0 0) +
    r₂ • ((-Complex.I) • pauli4 3 1 0 3) + r₃ • (Complex.I • pauli4 3 0 0 3)
  have hY_eq : Y = K_422 * directSumMatrix (by decide : 2 ≤ 4) 0 S * K_422ᴴ := by
    have hCY : C_422ᴴ *
        (r₁ • pauliPair4 1 1 3 + r₂ • pauliPair4 2 1 3 + r₃ • pauliPair4 3 1 3) * C_422 = Y := by
      simp only [Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        C_422_conj_pauliPair4_1_13, C_422_conj_pauliPair4_2_13, C_422_conj_pauliPair4_3_13]
    rw [← hCY, ← hS_eq, stabilizerEmbed_def]
    calc C_422ᴴ * (C_422 * K_422 * directSumMatrix (by decide : 2 ≤ 4) 0 S * K_422ᴴ * C_422ᴴ) *
            C_422
        = (C_422ᴴ * C_422) * (K_422 * directSumMatrix (by decide : 2 ≤ 4) 0 S * K_422ᴴ) *
            (C_422ᴴ * C_422) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [C_422_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
  let eT := tensorEquiv 4 2 (by decide)
  have hK_zero : ∀ i j : Fin 4, Y (eT (i, 0)) (eT (j, 0)) = 0 := fun i j ↦ by
    have hv : Y *ᵥ Pi.single (eT (j, 0)) 1 = 0 := by
      rw [hY_eq, show eT (j, 0) = tensorEquiv 4 2 (by decide) (j, 0) from rfl,
        ← canonicalK_mulVec_inl_single 4 2 (by decide) j, ← K_422_def, Matrix.mulVec_mulVec]
      have hket : (Pi.single (directSumEquiv 4 2 (by decide) (Sum.inl j)) (1 : ℂ)) =
          ketDirectSumZero (by decide : 2 ≤ 4) (Pi.single j 1) := by
        ext r; obtain ⟨s | s, rfl⟩ := (directSumEquiv 4 2 (by decide)).surjective r
        · rw [ketDirectSumZero_inl]; simp [Pi.single_apply]
        · rw [ketDirectSumZero_inr]; simp
      rw [Matrix.mul_assoc _ K_422ᴴ K_422, K_422_conjTranspose_mul, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hket, directSumMatrix_mulVec_ketDirectSumZero, Matrix.zero_mulVec,
        ketDirectSumZero_zero, Matrix.mulVec_zero]
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hv (eT (i, 0))
  have hp4_eval : ∀ (a₀ a₁ a₂ a₃ i j : Fin 4),
      pauli4 a₀ a₁ a₂ a₃ (eT (i, 0)) (eT (j, 0)) = pauli2 a₀ a₁ i j * pauli2 a₂ a₃ 0 0 := by
    intro a₀ a₁ a₂ a₃ i j; rw [pauli4_eq_pauli2_kronecker, Matrix.reindex_apply,
      Matrix.submatrix_apply, show (tensorEquiv 4 2 (by decide)).symm (eT (i, 0)) = (i, 0) from
        Equiv.symm_apply_apply _ _, show (tensorEquiv 4 2 (by decide)).symm (eT (j, 0)) = (j, 0)
        from Equiv.symm_apply_apply _ _, Matrix.kronecker_apply]
  have h00 := hK_zero 0 0; have h01 := hK_zero 0 1; have h23 := hK_zero 2 3
  simp only [Y, Matrix.add_apply, Matrix.smul_apply, hp4_eval, pauli2_apply,
    Complex.real_smul, smul_eq_mul] at h00 h01 h23
  have hr3 : r₃ = 0 := by have h := congrArg Complex.im h00; simp at h; linarith
  have hr12_sub : r₁ - r₂ = 0 := by have h := congrArg Complex.im h01; simp [hr3] at h; linarith
  have hr12_add : r₁ + r₂ = 0 := by have h := congrArg Complex.im h23; simp [hr3] at h; linarith
  simp [show r₁ = 0 by linarith, show r₂ = 0 by linarith, hr3]
private lemma conj_C422_stabilizer (S : LieAlgebra.Unitary.su (Fin (2 ^ 4 - 2 ^ 2))) :
    (unitaryConjSu C_422_mem_unitaryGroup
      (stabilizerInclusion (by decide : 2 ≤ 4) K_422_mem_unitaryGroup S)).1 =
      stabilizerEmbed (by decide : 2 ≤ 4) C_422 K_422 S.1 := by
  simp only [unitaryConjSu_apply, stabilizerInclusion_apply, stabilizerEmbed_def, Matrix.mul_assoc]
private lemma conj_C422_naive (H : LieAlgebra.Unitary.su (Fin (2 ^ 2))) :
    (unitaryConjSu C_422_mem_unitaryGroup
      (naiveEncodedSu (by decide : 2 ≤ 4) K_422_mem_unitaryGroup H)).1 =
      naivePhysicalHamiltonian (by decide : 2 ≤ 4) C_422 K_422 H.1 := by
  simp only [unitaryConjSu_apply, naiveEncodedSu_val, naivePhysicalHamiltonian_def,
    Matrix.mul_assoc]

/-- On `toyConnectivityGraph`, the composite linear operator `M ∘ A` from `su(12)` to `su(16)` is
injective. -/
theorem toy_incompatibility_comp_stabilizerInclusion_injective :
    Function.Injective
      ((incompatibilityMap C_422_mem_unitaryGroup (graphAccessibleSubalgebra toyConnectivityGraph)
        (graphAccessibleSubalgebra_le_su toyConnectivityGraph)).comp
        (stabilizerInclusion (by decide : 2 ≤ 4) K_422_mem_unitaryGroup)) := by
  intro S₁ S₂ h; rw [← sub_eq_zero] at h ⊢; rw [← map_sub] at h; set S := S₁ - S₂
  rw [ContinuousLinearMap.comp_apply, incompatibilityMap_apply, sub_eq_zero,
    projAccessible_eq_self_iff, conj_C422_stabilizer] at h
  have hstab := (mem_stabilizerSubalgebra_iff (by decide : 2 ≤ 4) C_422 K_422
    C_422_mem_unitaryGroup K_422_mem_unitaryGroup _).mpr ⟨S.1, S.2, rfl⟩
  have hmem_bot : stabilizerEmbed (by decide : 2 ≤ 4) C_422 K_422 S.1 ∈
      (⊥ : Submodule ℝ (Matrix (Fin 16) (Fin 16) ℂ)) := by
    rw [← toyAccessible_inf_stabilizerSubalgebra_eq_bot]; exact ⟨h, hstab⟩
  rw [Submodule.mem_bot, ← stabilizerEmbed_zero (by decide : 2 ≤ 4) C_422 K_422] at hmem_bot
  exact Subtype.ext (stabilizerEmbed_injective (by decide : 2 ≤ 4)
    C_422_mem_unitaryGroup K_422_mem_unitaryGroup hmem_bot)

/-- On `toyConnectivityGraph`, the Moore--Penrose stabilizer `projectionMinimizer` for
`H_logical_CNOT` uniquely equals `D_SWAP_24`. -/
theorem toy_projectionMinimizer_eq_D_SWAP_24 :
    projectionMinimizer (by decide : 2 ≤ 4) C_422_mem_unitaryGroup K_422_mem_unitaryGroup
      (graphAccessibleSubalgebra toyConnectivityGraph)
      (graphAccessibleSubalgebra_le_su toyConnectivityGraph)
      ⟨H_logical_CNOT, H_logical_CNOT_mem_su⟩ = ⟨D_SWAP_24, D_SWAP_24_mem_su⟩ := by
  let ℋ := graphAccessibleSubalgebra toyConnectivityGraph
  let hℋ := graphAccessibleSubalgebra_le_su toyConnectivityGraph
  let H_log : LieAlgebra.Unitary.su (Fin (2 ^ 2)) := ⟨H_logical_CNOT, H_logical_CNOT_mem_su⟩
  let D_su : LieAlgebra.Unitary.su (Fin (2 ^ 4 - 2 ^ 2)) := ⟨D_SWAP_24, D_SWAP_24_mem_su⟩
  symm; refine projectionMinimizer_unique_of_injective (by decide : 2 ≤ 4) C_422_mem_unitaryGroup
    K_422_mem_unitaryGroup ℋ hℋ H_log toy_incompatibility_comp_stabilizerInclusion_injective ?_
  have hmem : (unitaryConjSu C_422_mem_unitaryGroup
      (naiveEncodedSu (by decide : 2 ≤ 4) K_422_mem_unitaryGroup H_log) +
    unitaryConjSu C_422_mem_unitaryGroup
      (stabilizerInclusion (by decide : 2 ≤ 4) K_422_mem_unitaryGroup D_su)).1 ∈ ℋ := by
    change (unitaryConjSu C_422_mem_unitaryGroup _).1 +
      (unitaryConjSu C_422_mem_unitaryGroup _).1 ∈ ℋ
    rw [conj_C422_naive, conj_C422_stabilizer]
    change naivePhysicalHamiltonian (by decide : 2 ≤ 4) C_422 K_422 H_logical_CNOT +
      stabilizerEmbed (by decide : 2 ≤ 4) C_422 K_422 D_SWAP_24 ∈ ℋ
    rw [← H_naive_CNOT_def, ← H_SWAP_24_sub_H_naive_CNOT_eq, add_sub_cancel]
    exact H_SWAP_24_mem_toyAccessible
  have hloss0 : compilationLoss (by decide : 2 ≤ 4) C_422_mem_unitaryGroup K_422_mem_unitaryGroup
      ℋ hℋ H_log D_su = 0 := by
    rw [compilationLoss_eq_norm_sq, sub_neg_eq_add, ← compilation_residual_eq,
      (projAccessible_eq_self_iff _ _ _).mpr hmem, sub_self, norm_zero]; norm_num
  intro H'; rw [hloss0]
  exact compilationLoss_nonneg (by decide : 2 ≤ 4) C_422_mem_unitaryGroup K_422_mem_unitaryGroup
    ℋ hℋ H_log H'
/-- On `toyConnectivityGraph`, least-squares stabilizer compilation `compiledHamiltonian` recovers
the exact physical SWAP Hamiltonian `H_SWAP_24`. -/
theorem toy_compiledHamiltonian_eq_H_SWAP_24 :
    (compiledHamiltonian (by decide : 2 ≤ 4) C_422_mem_unitaryGroup K_422_mem_unitaryGroup
      (graphAccessibleSubalgebra toyConnectivityGraph)
      (graphAccessibleSubalgebra_le_su toyConnectivityGraph)
      ⟨H_logical_CNOT, H_logical_CNOT_mem_su⟩).1 = H_SWAP_24 := by
  rw [compiledHamiltonian_val, toy_projectionMinimizer_eq_D_SWAP_24, ← H_naive_CNOT_def,
    ← H_SWAP_24_sub_H_naive_CNOT_eq, add_sub_cancel]

/-! ### Section 4: Section 4.2 4-Cycle Graph, Inaccessible Stabilizers, and Sparsity Contrast -/

private lemma pauli4Raw_sub_left (A₁ A₂ B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (((A₁ - A₂) ⊗ₖ B) ⊗ₖ (C ⊗ₖ D)).reindex fin16ProdEquiv fin16ProdEquiv =
      ((A₁ ⊗ₖ B) ⊗ₖ (C ⊗ₖ D)).reindex fin16ProdEquiv fin16ProdEquiv -
        ((A₂ ⊗ₖ B) ⊗ₖ (C ⊗ₖ D)).reindex fin16ProdEquiv fin16ProdEquiv := by
  simp only [sub_eq_add_neg, Matrix.add_kronecker, neg_kronecker, reindex_add, reindex_neg]
private lemma pauli4Raw_sub_third (A B C₁ C₂ D : Matrix (Fin 2) (Fin 2) ℂ) :
    ((A ⊗ₖ B) ⊗ₖ ((C₁ - C₂) ⊗ₖ D)).reindex fin16ProdEquiv fin16ProdEquiv =
      ((A ⊗ₖ B) ⊗ₖ (C₁ ⊗ₖ D)).reindex fin16ProdEquiv fin16ProdEquiv -
        ((A ⊗ₖ B) ⊗ₖ (C₂ ⊗ₖ D)).reindex fin16ProdEquiv fin16ProdEquiv := by
  simp only [sub_eq_add_neg, Matrix.add_kronecker, Matrix.kronecker_add, neg_kronecker,
    kronecker_neg, reindex_add, reindex_neg]
private lemma double_bracket_pauliPair4_cycle4 (u b : Fin 4) :
    ⁅⁅pauliPair4 u 0 2, pauliPair4 b 0 1⁆, pauliPair4 b 2 3⁆ = (-Complex.I) •
      ((((pauliMat u * pauliMat b - pauliMat b * pauliMat u) ⊗ₖ pauliMat b) ⊗ₖ
        ((pauliMat u * pauliMat b - pauliMat b * pauliMat u) ⊗ₖ pauliMat b)).reindex
        fin16ProdEquiv fin16ProdEquiv) := by
  have hp1 : pauliPair4 u 0 2 = Complex.I • pauli4 u 0 u 0 := by
    rw [pauliPair4_def, singlePauli4_mul_singlePauli4_of_ne (by decide)]; simp
  have hp2 : pauliPair4 b 0 1 = Complex.I • pauli4 b b 0 0 := by
    rw [pauliPair4_def, singlePauli4_mul_singlePauli4_of_ne (by decide)]; simp
  have hp3 : pauliPair4 b 2 3 = Complex.I • pauli4 0 0 b b := by
    rw [pauliPair4_def, singlePauli4_mul_singlePauli4_of_ne (by decide)]; simp
  let M12 : Matrix (Fin 16) (Fin 16) ℂ :=
    (((pauliMat u * pauliMat b - pauliMat b * pauliMat u) ⊗ₖ pauliMat b) ⊗ₖ
      (pauliMat u ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))).reindex fin16ProdEquiv fin16ProdEquiv
  have h12 : ⁅pauliPair4 u 0 2, pauliPair4 b 0 1⁆ = -M12 := by
    change (pauliPair4 u 0 2) * (pauliPair4 b 0 1) - (pauliPair4 b 0 1) * (pauliPair4 u 0 2) = _
    rw [hp1, hp2, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      smul_smul, Complex.I_mul_I, ← smul_sub, neg_one_smul, pauli4_mul_pauli4, pauli4_mul_pauli4]
    simp only [pauliMat_zero, Matrix.one_mul, Matrix.mul_one, ← pauli4Raw_sub_left]; rfl
  have hmul1 : M12 * pauli4 0 0 b b =
      (((pauliMat u * pauliMat b - pauliMat b * pauliMat u) ⊗ₖ pauliMat b) ⊗ₖ
        ((pauliMat u * pauliMat b) ⊗ₖ pauliMat b)).reindex fin16ProdEquiv fin16ProdEquiv := by
    dsimp only [M12]; rw [pauli4_def, reindex_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp [pauliMat_zero]
  have hmul2 : pauli4 0 0 b b * M12 =
      (((pauliMat u * pauliMat b - pauliMat b * pauliMat u) ⊗ₖ pauliMat b) ⊗ₖ
        ((pauliMat b * pauliMat u) ⊗ₖ pauliMat b)).reindex fin16ProdEquiv fin16ProdEquiv := by
    dsimp only [M12]; rw [pauli4_def, reindex_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp [pauliMat_zero]
  have hlin : -(Complex.I • (M12 * pauli4 0 0 b b)) - Complex.I • -(pauli4 0 0 b b * M12) =
      (-Complex.I) • (M12 * pauli4 0 0 b b - pauli4 0 0 b b * M12) := by ext i j; simp; ring
  change ⁅pauliPair4 u 0 2, pauliPair4 b 0 1⁆ * pauliPair4 b 2 3 -
    pauliPair4 b 2 3 * ⁅pauliPair4 u 0 2, pauliPair4 b 0 1⁆ = _
  rw [h12, hp3, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_neg, Matrix.mul_smul, hlin,
    hmul1, hmul2, ← pauli4Raw_sub_third]
private lemma I_smul_pauli4_abab_mem_cycle4 {a b u : Fin 4} {s : ℂ} (hs : s * s = -1)
    (hub : pauliMat u * pauliMat b = s • pauliMat a) :
    Complex.I • pauli4 a b a b ∈ graphAccessibleSubalgebra cycle4ConnectivityGraph := by
  let ℋ := graphAccessibleSubalgebra cycle4ConnectivityGraph
  have h_ne_zero : ∀ {x y : Fin 4}, pauliMat x = s • pauliMat y → False := fun {x y} hxy ↦ by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
      calc (1 : Matrix (Fin 2) (Fin 2) ℂ) = pauliMat x * pauliMat x := (pauliMat_mul_self x).symm
        _ = (s * s) • (pauliMat y * pauliMat y) := by
              rw [hxy, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = -1 := by rw [hs, pauliMat_mul_self, neg_one_smul]
    have h00 := congrFun (congrFun h1 0) 0
    simp only [Matrix.one_apply_eq, Matrix.neg_apply] at h00; norm_num at h00
  have hu0 : u ≠ 0 := fun h ↦ h_ne_zero (by simpa [h] using hub)
  have hb0 : b ≠ 0 := fun h ↦ h_ne_zero (by simpa [h] using hub)
  have hub_ne : u ≠ b :=
    fun h ↦ h_ne_zero (by simpa [h, pauliMat_mul_self, ← pauliMat_zero] using hub)
  have hcomm_ub : pauliMat u * pauliMat b - pauliMat b * pauliMat u = (2 * s) • pauliMat a := by
    rw [pauliMat_anticomm hb0 hu0 hub_ne.symm, sub_neg_eq_add, ← two_smul ℂ, hub, smul_smul]
  have hbr : ⁅⁅pauliPair4 u 0 2, pauliPair4 b 0 1⁆, pauliPair4 b 2 3⁆ ∈ ℋ :=
    ℋ.lie_mem (ℋ.lie_mem (pauliPair4_mem_graphAccessibleSubalgebra hu0 (by simp))
      (pauliPair4_mem_graphAccessibleSubalgebra hb0 (by simp)))
      (pauliPair4_mem_graphAccessibleSubalgebra hb0 (by simp))
  rw [double_bracket_pauliPair4_cycle4, hcomm_ub, Matrix.smul_kronecker, Matrix.smul_kronecker,
    Matrix.kronecker_smul, reindex_smul, reindex_smul, smul_smul, smul_smul, ← pauli4_def] at hbr
  have hcoeff : -Complex.I * (2 * s) * (2 * s) = ((4 : ℝ) : ℂ) * Complex.I := by
    calc -Complex.I * (2 * s) * (2 * s) = -Complex.I * (4 * (s * s)) := by ring
      _ = ((4 : ℝ) : ℂ) * Complex.I := by rw [hs]; push_cast; ring
  rw [hcoeff, ← smul_smul] at hbr; have hquarter := ℋ.smul_mem (1 / 4 : ℝ) hbr
  rw [← IsScalarTower.algebraMap_smul ℂ (1 / 4 : ℝ), smul_smul] at hquarter
  norm_num at hquarter; exact hquarter

/-- `H_naive_CNOT` belongs to the accessible Lie subalgebra of `cycle4ConnectivityGraph`. -/
theorem H_naive_CNOT_mem_cycle4Accessible :
    H_naive_CNOT ∈ graphAccessibleSubalgebra cycle4ConnectivityGraph := by
  let ℋ := graphAccessibleSubalgebra cycle4ConnectivityGraph
  have h13_mem : ∀ a : Fin 4, a ≠ 0 → Complex.I • pauli4 0 a 0 a ∈ ℋ := fun a ha ↦ by
    have heq : pauliPair4 a 1 3 = Complex.I • pauli4 0 a 0 a := by
      rw [pauliPair4_def, singlePauli4_mul_singlePauli4_of_ne (by decide)]; simp
    exact heq ▸ pauliPair4_mem_graphAccessibleSubalgebra ha (by simp)
  have h02_mem : ∀ a : Fin 4, a ≠ 0 → Complex.I • pauli4 a 0 a 0 ∈ ℋ := fun a ha ↦ by
    have heq : pauliPair4 a 0 2 = Complex.I • pauli4 a 0 a 0 := by
      rw [pauliPair4_def, singlePauli4_mul_singlePauli4_of_ne (by decide)]; simp
    exact heq ▸ pauliPair4_mem_graphAccessibleSubalgebra ha (by simp)
  have h01 := h13_mem 1 (by decide); have h02 := h13_mem 2 (by decide)
  have h03 := h13_mem 3 (by decide); have h10 := h02_mem 1 (by decide)
  have h20 := h02_mem 2 (by decide); have h30 := h02_mem 3 (by decide)
  have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hni2 : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg]; exact Complex.I_mul_I
  let f := @I_smul_pauli4_abab_mem_cycle4
  have h12 := f hni2 pauliMat_three_mul_two; have h13 := f hi2 pauliMat_two_mul_three
  have h21 := f hi2 pauliMat_three_mul_one; have h23 := f hni2 pauliMat_one_mul_three
  have h31 := f hni2 pauliMat_two_mul_one; have h32 := f hi2 pauliMat_one_mul_two
  let T : Matrix (Fin 16) (Fin 16) ℂ :=
    -(Complex.I • pauli4 0 1 0 1) - (Complex.I • pauli4 0 2 0 2) - (Complex.I • pauli4 0 3 0 3) +
      (Complex.I • pauli4 1 0 1 0) - (Complex.I • pauli4 1 2 1 2) - (Complex.I • pauli4 1 3 1 3) +
      (Complex.I • pauli4 2 0 2 0) - (Complex.I • pauli4 2 1 2 1) - (Complex.I • pauli4 2 3 2 3) -
      (Complex.I • pauli4 3 0 3 0) + (Complex.I • pauli4 3 1 3 1) + (Complex.I • pauli4 3 2 3 2)
  have hcomb : T ∈ ℋ := by
    dsimp only [T]; repeat' first | apply ℋ.add_mem | apply ℋ.sub_mem | apply ℋ.neg_mem
    all_goals assumption
  have hreal : ∀ M : Matrix (Fin 16) (Fin 16) ℂ,
      (Real.pi / 16 : ℝ) • (Complex.I • M) = (Complex.I * Real.pi / 16) • M := fun M ↦ by
    rw [← IsScalarTower.algebraMap_smul ℂ (Real.pi / 16), smul_smul]; congr 1
    change ((Real.pi / 16 : ℝ) : ℂ) * Complex.I = Complex.I * (Real.pi : ℂ) / 16; push_cast; ring
  have heq : (Real.pi / 16 : ℝ) • T = H_naive_CNOT := by
    dsimp only [T]; rw [H_naive_CNOT_eq_twelve_pauli]
    simp only [sub_eq_add_neg, smul_add, smul_neg, hreal]
  exact heq ▸ ℋ.smul_mem (Real.pi / 16 : ℝ) hcomb
/-- `H_logical_CNOT` is naively accessible under `cycle4ConnectivityGraph`. -/
theorem isNaivelyAccessible_cycle4_CNOT :
    IsNaivelyAccessible (by decide : 2 ≤ 4) C_422 K_422
      (graphAccessibleSubalgebra cycle4ConnectivityGraph)
      ⟨H_logical_CNOT, H_logical_CNOT_mem_su⟩ := by
  rw [isNaivelyAccessible_iff, ← H_naive_CNOT_def]; exact H_naive_CNOT_mem_cycle4Accessible
/-- `H_SWAP_24` also belongs to the accessible Lie subalgebra of `cycle4ConnectivityGraph`. -/
theorem H_SWAP_24_mem_cycle4Accessible :
    H_SWAP_24 ∈ graphAccessibleSubalgebra cycle4ConnectivityGraph := by
  have hle : graphAccessibleSubalgebra toyConnectivityGraph ≤
      graphAccessibleSubalgebra cycle4ConnectivityGraph := by
    rw [graphAccessibleSubalgebra_def, LieSubalgebra.lieSpan_le]
    rintro M ⟨a, p, q, ha, hadj, rfl⟩; refine pauliPair4_mem_graphAccessibleSubalgebra ha ?_
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  exact hle H_SWAP_24_mem_toyAccessible
/-- On `cycle4ConnectivityGraph`, the Moore--Penrose optimal stabilizer `projectionMinimizer` for
`H_logical_CNOT` is `0`. -/
theorem cycle4_projectionMinimizer_eq_zero :
    projectionMinimizer (by decide : 2 ≤ 4) C_422_mem_unitaryGroup K_422_mem_unitaryGroup
      (graphAccessibleSubalgebra cycle4ConnectivityGraph)
      (graphAccessibleSubalgebra_le_su cycle4ConnectivityGraph)
      ⟨H_logical_CNOT, H_logical_CNOT_mem_su⟩ = 0 :=
  (projectionMinimizer_eq_zero_of_isNaivelyAccessible (by decide : 2 ≤ 4) C_422_mem_unitaryGroup
    K_422_mem_unitaryGroup (graphAccessibleSubalgebra cycle4ConnectivityGraph)
    (graphAccessibleSubalgebra_le_su cycle4ConnectivityGraph) isNaivelyAccessible_cycle4_CNOT).1
/-- On `cycle4ConnectivityGraph`, `compiledHamiltonian` returns `H_naive_CNOT` unchanged. -/
theorem cycle4_compiledHamiltonian_eq_H_naive_CNOT :
    (compiledHamiltonian (by decide : 2 ≤ 4) C_422_mem_unitaryGroup K_422_mem_unitaryGroup
      (graphAccessibleSubalgebra cycle4ConnectivityGraph)
      (graphAccessibleSubalgebra_le_su cycle4ConnectivityGraph)
      ⟨H_logical_CNOT, H_logical_CNOT_mem_su⟩).1 = H_naive_CNOT :=
  (projectionMinimizer_eq_zero_of_isNaivelyAccessible (by decide : 2 ≤ 4) C_422_mem_unitaryGroup
    K_422_mem_unitaryGroup (graphAccessibleSubalgebra cycle4ConnectivityGraph)
    (graphAccessibleSubalgebra_le_su cycle4ConnectivityGraph) isNaivelyAccessible_cycle4_CNOT).2

/-- Existence of a stabilizer element `S ∈ su(12)` whose induced implementation
`H_naive_CNOT + stabilizerEmbed ... S` of logical CNOT lies outside the 4-cycle accessible Lie
subalgebra `ℋ_cycle4`. -/
theorem exists_inaccessible_stabilizer_cycle4 :
    ∃ S ∈ LieAlgebra.Unitary.su (Fin 12),
      H_naive_CNOT + stabilizerEmbed (by decide : 2 ≤ 4) C_422 K_422 S ∉
        graphAccessibleSubalgebra cycle4ConnectivityGraph := by
  have hm : ∀ q : Fin (2 ^ (4 - 2)), q ≠ 0 →
      ∃ m : Fin (2 ^ 4 - 2 ^ 2), canonicalKEquiv 4 2 (by decide) (Sum.inr m) = (0, q) := by
    intro q hq; obtain ⟨s | m, hs⟩ := (canonicalKEquiv 4 2 (by decide)).surjective (0, q)
    · rw [canonicalKEquiv_inl] at hs; exact absurd (Prod.mk.inj hs).2.symm hq
    · exact ⟨m, hs⟩
  obtain ⟨m₀, hm₀⟩ := hm 1 (by decide); obtain ⟨m₁, hm₁⟩ := hm 2 (by decide)
  have hm_ne : m₀ ≠ m₁ := fun h ↦ absurd (Prod.mk.inj (hm₀.symm.trans (h ▸ hm₁))).2 (by decide)
  let S₀ : Matrix (Fin (2 ^ 4 - 2 ^ 2)) (Fin (2 ^ 4 - 2 ^ 2)) ℂ :=
    Matrix.single m₀ m₁ 1 - Matrix.single m₁ m₀ 1
  have hS₀_su : S₀ ∈ LieAlgebra.Unitary.su (Fin 12) := by
    rw [LieAlgebra.Unitary.mem_su]; refine ⟨?_, ?_⟩
    · ext i j; simp only [S₀, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.single_apply, star_sub, apply_ite star, star_one, star_zero]
      simp only [and_comm (a := m₀ = j), and_comm (a := m₁ = j)]; ring
    · rw [Matrix.trace_sub]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
      simp [show ∀ x, ¬(m₀ = x ∧ m₁ = x) from fun _ ⟨a, b⟩ ↦ hm_ne (a.trans b.symm),
        show ∀ x, ¬(m₁ = x ∧ m₀ = x) from fun _ ⟨a, b⟩ ↦ hm_ne.symm (a.trans b.symm)]
  refine ⟨S₀, hS₀_su, fun hmem ↦ ?_⟩
  have hle_Z4 : graphAccessibleSubalgebra cycle4ConnectivityGraph ≤
      centralizerLieSubalgebra (pauli4 3 3 3 3) := by
    rw [graphAccessibleSubalgebra_def, LieSubalgebra.lieSpan_le]
    rintro M ⟨a, p, q, _, hadj, rfl⟩; have hpq := cycle4ConnectivityGraph.ne_of_adj hadj
    change pauliPair4 a p q * pauli4 3 3 3 3 = pauli4 3 3 3 3 * pauliPair4 a p q
    fin_cases a <;> fin_cases p <;> fin_cases q <;> simp_all [pauliPair4_def, pauli4_mul]
  have hcomm_E : stabilizerEmbed (by decide : 2 ≤ 4) C_422 K_422 S₀ * pauli4 3 3 3 3 =
      pauli4 3 3 3 3 * stabilizerEmbed (by decide : 2 ≤ 4) C_422 K_422 S₀ :=
    hle_Z4 (by simpa only [add_sub_cancel_left] using (graphAccessibleSubalgebra
      cycle4ConnectivityGraph).sub_mem hmem H_naive_CNOT_mem_cycle4Accessible)
  let DZ : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℂ := K_422ᴴ * pauli4 0 0 0 3 * K_422
  have hCZ4 : C_422ᴴ * pauli4 3 3 3 3 * C_422 = pauli4 0 0 0 3 :=
    C_422_conjTranspose_conj_of_conj _ _
      (by simpa only [pauliZ4_def, singlePauli4_three] using C_422_conj_pauliZ4_3)
  have hCK_inv : (C_422 * K_422) * (K_422ᴴ * C_422ᴴ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul] using
      Matrix.mem_unitaryGroup_iff.mp
        (Submonoid.mul_mem _ C_422_mem_unitaryGroup K_422_mem_unitaryGroup)
  let CK_conj : Matrix (Fin 16) (Fin 16) ℂ → Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℂ :=
    fun M ↦ K_422ᴴ * C_422ᴴ * M * C_422 * K_422
  have hCK_mul : ∀ A B, CK_conj (A * B) = CK_conj A * CK_conj B := fun A B ↦ by
    calc K_422ᴴ * C_422ᴴ * (A * B) * C_422 * K_422
        = (K_422ᴴ * C_422ᴴ * A) * ((C_422 * K_422) * (K_422ᴴ * C_422ᴴ)) * (B * C_422 * K_422) := by
          rw [hCK_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = CK_conj A * CK_conj B := by simp only [CK_conj, Matrix.mul_assoc]
  have hCK_E : CK_conj (stabilizerEmbed (by decide : 2 ≤ 4) C_422 K_422 S₀) =
      directSumMatrix (by decide : 2 ≤ 4) 0 S₀ := by
    dsimp only [CK_conj]; rw [stabilizerEmbed_def]
    calc K_422ᴴ * C_422ᴴ * (C_422 * K_422 * directSumMatrix (by decide : 2 ≤ 4) 0 S₀ *
          K_422ᴴ * C_422ᴴ) * C_422 * K_422
        = (K_422ᴴ * (C_422ᴴ * C_422) * K_422) * directSumMatrix (by decide : 2 ≤ 4) 0 S₀ *
            (K_422ᴴ * (C_422ᴴ * C_422) * K_422) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [C_422_conjTranspose_mul, Matrix.mul_one, K_422_conjTranspose_mul, Matrix.one_mul,
          Matrix.mul_one]
  have hcomm_D : directSumMatrix (by decide : 2 ≤ 4) 0 S₀ * DZ =
      DZ * directSumMatrix (by decide : 2 ≤ 4) 0 S₀ := by
    have h := congrArg CK_conj hcomm_E
    have hCK_Z : CK_conj (pauli4 3 3 3 3) = DZ := by
      dsimp only [CK_conj, DZ]; rw [← hCZ4]; simp only [Matrix.mul_assoc]
    rwa [hCK_mul, hCK_mul, hCK_E, hCK_Z] at h
  let r₀ : Fin (2 ^ 4) := directSumEquiv 4 2 (by decide) (Sum.inr m₀)
  let r₁ : Fin (2 ^ 4) := directSumEquiv 4 2 (by decide) (Sum.inr m₁)
  have hDZ_diag : ∀ m : Fin (2 ^ 4 - 2 ^ 2),
      let r := directSumEquiv 4 2 (by decide) (Sum.inr m)
      let p := canonicalKEquiv 4 2 (by decide) (Sum.inr m)
      DZ r r = pauli2 0 0 p.1 p.1 * pauli2 0 3 p.2 p.2 := fun m ↦ by
    dsimp only [DZ]; rw [pauli4_eq_pauli2_kronecker, K_422_conjTranspose_mul_reindex_mul_K_422]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_symm]; exact Matrix.kroneckerMap_apply _ _ _ _ _
  have hDZ_off : DZ r₁ r₁ = 1 ∧ DZ r₀ r₀ = -1 := by
    dsimp only [r₀, r₁]; rw [hDZ_diag m₁, hDZ_diag m₀, hm₀, hm₁]; simp [pauli2_apply]
  have hlhs : (directSumMatrix (by decide : 2 ≤ 4) 0 S₀ * DZ) r₀ r₁ = DZ r₁ r₁ := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp (directSumEquiv 4 2 (by decide)), Fintype.sum_sum_type]
    simp only [r₀, r₁, directSumMatrix_apply_inr_inl, zero_mul, Finset.sum_const_zero, zero_add,
      directSumMatrix_apply_inr_inr, S₀, Matrix.sub_apply, Matrix.single_apply]
    exact (Finset.sum_eq_single m₁ (fun x _ hx ↦ by simp [Ne.symm hx, hm_ne.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [hm_ne.symm])
  have hrhs : (DZ * directSumMatrix (by decide : 2 ≤ 4) 0 S₀) r₀ r₁ = DZ r₀ r₀ := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp (directSumEquiv 4 2 (by decide)), Fintype.sum_sum_type]
    simp only [r₀, r₁, directSumMatrix_apply_inl_inr, mul_zero, Finset.sum_const_zero, zero_add,
      directSumMatrix_apply_inr_inr, S₀, Matrix.sub_apply, Matrix.single_apply]
    exact (Finset.sum_eq_single m₀ (fun x _ hx ↦ by simp [Ne.symm hx, hm_ne])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [hm_ne])
  have hentry := congrFun (congrFun hcomm_D r₀) r₁
  rw [hlhs, hrhs, hDZ_off.1, hDZ_off.2] at hentry; norm_num at hentry

/-- Support of a `16 × 16` matrix in the 4-qubit Pauli basis `{pauli4 a₀ a₁ a₂ a₃}`, consisting of
all index 4-tuples with nonzero Hilbert--Schmidt inner product. -/
def pauli4Support (H : Matrix (Fin 16) (Fin 16) ℂ) : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  Finset.univ.filter fun idx ↦ hsInner (pauli4 idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) H ≠ 0
/-- Membership characterization for `pauli4Support`. -/
@[simp] theorem mem_pauli4Support_iff (H : Matrix (Fin 16) (Fin 16) ℂ)
    (idx : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    idx ∈ pauli4Support H ↔ hsInner (pauli4 idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) H ≠ 0 := by
  simp [pauli4Support]
private lemma pauli4Support_smul_sum (S : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4))
    (w : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℂ) (hw : ∀ idx ∈ S, w idx ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    pauli4Support (c • ∑ j ∈ S, w j • pauli4 j.1 j.2.1 j.2.2.1 j.2.2.2) = S := by
  ext idx; rw [mem_pauli4Support_iff, hsInner_def, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_sum, Matrix.trace_sum]
  have hterm : ∀ j : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      Matrix.trace ((pauli4 idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)ᴴ *
        (w j • pauli4 j.1 j.2.1 j.2.2.1 j.2.2.2)) = if idx = j then 16 * w j else 0 := fun j ↦ by
    rw [Matrix.mul_smul, Matrix.trace_smul, pauli4_hs_orthogonality, smul_eq_mul]
    by_cases h : idx = j; · subst h; simp; ring
    · simp [h]
  simp_rw [hterm]; rw [Finset.sum_ite_eq, smul_eq_mul]
  by_cases hmem : idx ∈ S <;> simp [hmem, hc, hw]
private def embed0A : Fin 4 ↪ Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  ⟨fun a ↦ (0, a, 0, a), fun _ _ h ↦ by cases h; rfl⟩
@[simp] private lemma embed0A_apply (a : Fin 4) : embed0A a = (0, a, 0, a) := rfl
private def embedAB : Fin 4 × Fin 4 ↪ Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  ⟨fun p ↦ (p.1, p.2, p.1, p.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩
private def swapPauliFinset : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  ((Finset.univ : Finset (Fin 4)).erase 0).map embed0A
private def twelvePauliFinset : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  (Finset.univ : Finset (Fin 4)).offDiag.map embedAB
private lemma sum_twelvePauliFinset (w : Fin 4 × Fin 4 → ℂ) :
    (∑ j ∈ twelvePauliFinset, w (j.1, j.2.1) • pauli4 j.1 j.2.1 j.2.2.1 j.2.2.2) =
      w (0, 1) • pauli4 0 1 0 1 + w (0, 2) • pauli4 0 2 0 2 + w (0, 3) • pauli4 0 3 0 3 +
      w (1, 0) • pauli4 1 0 1 0 + w (1, 2) • pauli4 1 2 1 2 + w (1, 3) • pauli4 1 3 1 3 +
      w (2, 0) • pauli4 2 0 2 0 + w (2, 1) • pauli4 2 1 2 1 + w (2, 3) • pauli4 2 3 2 3 +
      w (3, 0) • pauli4 3 0 3 0 + w (3, 1) • pauli4 3 1 3 1 + w (3, 2) • pauli4 3 2 3 2 := by
  have hoff : (Finset.univ : Finset (Fin 4)).offDiag =
      ((Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 4))).filter
        (fun p ↦ p.1 ≠ p.2) := by ext p; simp [Finset.mem_offDiag]
  rw [twelvePauliFinset, Finset.sum_map, hoff, Finset.sum_filter, Finset.sum_product]
  simp only [Fin.sum_univ_four, Fin.isValue, ne_eq, Fin.reduceEq, not_true_eq_false,
    not_false_eq_true, ↓reduceIte, embedAB, zero_add, add_zero]; abel

/-- `H_SWAP_24` has Pauli support cardinality `3` (`X₂ X₄`, `Y₂ Y₄`, `Z₂ Z₄`). -/
theorem card_pauli4Support_H_SWAP_24 : (pauli4Support H_SWAP_24).card = 3 := by
  have hc : -(Complex.I * (Real.pi : ℂ) / 4) ≠ 0 := by simp [Complex.I_ne_zero, Real.pi_ne_zero]
  have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin 4))
    (fun a ↦ (1 : ℂ) • pauli4 0 a 0 a) (Finset.mem_univ 0)
  rw [Fin.sum_univ_four] at htot
  have herase : ∑ a ∈ (Finset.univ : Finset (Fin 4)).erase 0, (1 : ℂ) • pauli4 0 a 0 a =
      pauli4 0 1 0 1 + pauli4 0 2 0 2 + pauli4 0 3 0 3 :=
    add_left_cancel (a := (1 : ℂ) • pauli4 0 0 0 0) (by simpa [add_assoc] using htot)
  have hsum : H_SWAP_24 = -(Complex.I * (Real.pi : ℂ) / 4) •
      ∑ j ∈ swapPauliFinset, (1 : ℂ) • pauli4 j.1 j.2.1 j.2.2.1 j.2.2.2 := by
    rw [swapPauliFinset, Finset.sum_map]; simp only [embed0A_apply]
    rw [herase, H_SWAP_24_def]; congr 1
    simp [pauliX4_def, pauliY4_def, pauliZ4_def, singlePauli4_one, singlePauli4_three, pauli4_mul,
      add_assoc]
  rw [hsum, pauli4Support_smul_sum swapPauliFinset (fun _ ↦ 1) (fun _ _ ↦ one_ne_zero) hc,
    swapPauliFinset, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
private def naivePauliWeight (p : Fin 4 × Fin 4) : ℂ :=
  if (p.1 = 1 ∧ p.2 = 0) ∨ (p.1 = 2 ∧ p.2 = 0) ∨ (p.1 = 3 ∧ p.2 = 1) ∨ (p.1 = 3 ∧ p.2 = 2)
  then 1 else -1
/-- `H_naive_CNOT` has Pauli support cardinality `12`. -/
theorem card_pauli4Support_H_naive_CNOT : (pauli4Support H_naive_CNOT).card = 12 := by
  have hw : ∀ idx ∈ twelvePauliFinset, naivePauliWeight (idx.1, idx.2.1) ≠ 0 := by
    intro idx _; dsimp only [naivePauliWeight]; split_ifs <;> norm_num
  have hc : Complex.I * (Real.pi : ℂ) / 16 ≠ 0 := by simp [Complex.I_ne_zero, Real.pi_ne_zero]
  have hsum : H_naive_CNOT = (Complex.I * (Real.pi : ℂ) / 16) •
      ∑ j ∈ twelvePauliFinset,
        naivePauliWeight (j.1, j.2.1) • pauli4 j.1 j.2.1 j.2.2.1 j.2.2.2 := by
    rw [sum_twelvePauliFinset, H_naive_CNOT_eq_twelve_pauli]; congr 1
    simp only [naivePauliWeight, Fin.isValue, Fin.reduceEq, and_self, and_true, and_false,
      or_self, or_true, or_false, ↓reduceIte, one_smul, neg_one_smul, sub_eq_add_neg]
  rw [hsum, pauli4Support_smul_sum twelvePauliFinset _ hw hc, twelvePauliFinset, Finset.card_map,
    Finset.offDiag_card]; decide

/-- Alternative 12-Pauli-term physical implementation `2 H_{CNOT_{1→2}} - H_{SWAP 2↔4}` of logical
CNOT on the `[[4, 2, 2]]` code, corresponding to stabilizer perturbation `-D_{SWAP 2↔4}`. -/
def H_alt_CNOT : Matrix (Fin 16) (Fin 16) ℂ := (2 : ℝ) • H_naive_CNOT - H_SWAP_24
/-- Definitional formula for `H_alt_CNOT`. -/
theorem H_alt_CNOT_def : H_alt_CNOT = (2 : ℝ) • H_naive_CNOT - H_SWAP_24 := by rfl
/-- Decomposition `H_alt_CNOT = H_naive_CNOT + stabilizerEmbed ... (-D_SWAP_24)`. -/
theorem H_alt_CNOT_eq_add_stabilizerEmbed :
    H_alt_CNOT = H_naive_CNOT + stabilizerEmbed (by decide : 2 ≤ 4) C_422 K_422 (-D_SWAP_24) := by
  have hneg : stabilizerEmbed (by decide : 2 ≤ 4) C_422 K_422 (-D_SWAP_24) =
      -(H_SWAP_24 - H_naive_CNOT) := by
    rw [← neg_one_smul ℝ D_SWAP_24, stabilizerEmbed_real_smul, neg_one_smul,
      H_SWAP_24_sub_H_naive_CNOT_eq]
  rw [H_alt_CNOT_def, two_smul ℝ H_naive_CNOT, hneg]; abel
/-- `H_alt_CNOT` belongs to the 4-cycle accessible Lie subalgebra `ℋ_cycle4`. -/
theorem H_alt_CNOT_mem_cycle4Accessible :
    H_alt_CNOT ∈ graphAccessibleSubalgebra cycle4ConnectivityGraph := by
  let ℋ := graphAccessibleSubalgebra cycle4ConnectivityGraph; rw [H_alt_CNOT_def]
  exact ℋ.sub_mem (ℋ.smul_mem 2 H_naive_CNOT_mem_cycle4Accessible) H_SWAP_24_mem_cycle4Accessible
/-- `H_alt_CNOT` belongs to `su(16)`. -/
theorem H_alt_CNOT_mem_su : H_alt_CNOT ∈ LieAlgebra.Unitary.su (Fin 16) :=
  graphAccessibleSubalgebra_le_su cycle4ConnectivityGraph H_alt_CNOT_mem_cycle4Accessible
/-- `H_alt_CNOT` is strictly distinct from `H_naive_CNOT`. -/
theorem H_alt_CNOT_ne_H_naive_CNOT : H_alt_CNOT ≠ H_naive_CNOT := fun h ↦
  H_SWAP_24_ne_H_naive_CNOT (sub_eq_zero.mp (by
    rw [H_alt_CNOT_def, two_smul ℝ H_naive_CNOT] at h
    calc H_SWAP_24 - H_naive_CNOT
        = H_naive_CNOT - ((H_naive_CNOT + H_naive_CNOT) - H_SWAP_24) := by abel
      _ = 0 := by rw [h, sub_self]))
/-- Exponentiating `H_alt_CNOT` implements the exact logical CNOT gate (up to global phase
`e^{-iπ/4}`) on every encoded state of the `[[4, 2, 2]]` code. -/
theorem exp_H_alt_CNOT_codespace_action (ψ : Fin 4 → ℂ) :
    NormedSpace.exp H_alt_CNOT *ᵥ (C_422 *ᵥ ketAncillaZero (by decide : 2 ≤ 4) ψ) =
      C_422 *ᵥ ketAncillaZero (by decide : 2 ≤ 4)
        (Complex.exp (-Complex.I * Real.pi / 4) • (CNOT_2q *ᵥ ψ)) := by
  have hneg_su : -D_SWAP_24 ∈ LieAlgebra.Unitary.su (Fin 12) :=
    (LieAlgebra.Unitary.su (Fin 12)).neg_mem D_SWAP_24_mem_su
  have hsuff := (stabilizer_equivalence_sufficient (hk := (by decide : 2 ≤ 4))
    C_422_mem_unitaryGroup K_422_isCodeBasisIsometry H_logical_CNOT_mem_su hneg_su
    H_alt_CNOT_eq_add_stabilizerEmbed).2 ψ
  rw [hsuff, naive_implementation_correct (hk := (by decide : 2 ≤ 4)) C_422_mem_unitaryGroup
    K_422_isCodeBasisIsometry, exp_H_logical_CNOT, Matrix.smul_mulVec]
private def altPauliWeight (p : Fin 4 × Fin 4) : ℂ :=
  if p.1 = 0 ∨ (p.1 = 1 ∧ p.2 = 0) ∨ (p.1 = 2 ∧ p.2 = 0) ∨
    (p.1 = 3 ∧ p.2 = 1) ∨ (p.1 = 3 ∧ p.2 = 2) then 1 else -1
/-- `H_alt_CNOT` has Pauli support cardinality `12`. -/
theorem card_pauli4Support_H_alt_CNOT : (pauli4Support H_alt_CNOT).card = 12 := by
  have hw : ∀ idx ∈ twelvePauliFinset, altPauliWeight (idx.1, idx.2.1) ≠ 0 := by
    intro idx _; dsimp only [altPauliWeight]; split_ifs <;> norm_num
  have hc : Complex.I * (Real.pi : ℂ) / 8 ≠ 0 := by simp [Complex.I_ne_zero, Real.pi_ne_zero]
  have hsum : H_alt_CNOT = (Complex.I * (Real.pi : ℂ) / 8) •
      ∑ j ∈ twelvePauliFinset,
        altPauliWeight (j.1, j.2.1) • pauli4 j.1 j.2.1 j.2.2.1 j.2.2.2 := by
    have hswap : H_SWAP_24 = (Complex.I * (Real.pi : ℂ) / 8) •
        (-(2 : ℂ) • (pauli4 0 1 0 1 + pauli4 0 2 0 2 + pauli4 0 3 0 3)) := by
      have h1 : H_SWAP_24 = -(Complex.I * (Real.pi : ℂ) / 4) •
          (pauli4 0 1 0 1 + pauli4 0 2 0 2 + pauli4 0 3 0 3) := by
        simp only [H_SWAP_24_def, pauliX4_def, pauliY4_def, pauliZ4_def, singlePauli4_one,
          singlePauli4_three, pauli4_mul]; simp
      rw [h1, smul_smul]; congr 1; ring
    have htwo_naive : (2 : ℝ) • H_naive_CNOT = (Complex.I * (Real.pi : ℂ) / 8) •
        (-pauli4 0 1 0 1 - pauli4 0 2 0 2 - pauli4 0 3 0 3 + pauli4 1 0 1 0 -
          pauli4 1 2 1 2 - pauli4 1 3 1 3 + pauli4 2 0 2 0 - pauli4 2 1 2 1 -
          pauli4 2 3 2 3 - pauli4 3 0 3 0 + pauli4 3 1 3 1 + pauli4 3 2 3 2) := by
      rw [H_naive_CNOT_eq_twelve_pauli, ← IsScalarTower.algebraMap_smul ℂ (2 : ℝ), smul_smul]
      congr 1; push_cast; ring
    rw [sum_twelvePauliFinset, H_alt_CNOT_def, htwo_naive, hswap, ← smul_sub]; congr 1
    simp only [altPauliWeight, Fin.isValue, Fin.reduceEq, and_self, and_true, and_false,
      or_self, or_true, or_false, ↓reduceIte, one_smul, sub_eq_add_neg, neg_smul, two_smul,
      smul_add]; abel
  rw [hsum, pauli4Support_smul_sum twelvePauliFinset _ hw hc, twelvePauliFinset, Finset.card_map,
    Finset.offDiag_card]; decide
/-- `H_alt_CNOT` is strictly distinct from `H_SWAP_24`. -/
theorem H_alt_CNOT_ne_H_SWAP_24 : H_alt_CNOT ≠ H_SWAP_24 := fun h ↦ by
  have hc := congrArg (fun M ↦ (pauli4Support M).card) h
  rw [card_pauli4Support_H_alt_CNOT, card_pauli4Support_H_SWAP_24] at hc
  exact absurd hc (by decide)

/-- Sparsity contrast on `cycle4ConnectivityGraph`: although the 3-Pauli implementation `H_SWAP_24`
lies in `ℋ_cycle4`, the unregularized Moore--Penrose pseudoinverse `compiledHamiltonian` returns
the 12-Pauli naive implementation (`3 < 12`). -/
theorem cycle4_compiledHamiltonian_not_sparsest :
    (pauli4Support H_SWAP_24).card <
      (pauli4Support
        (compiledHamiltonian (by decide : 2 ≤ 4) C_422_mem_unitaryGroup K_422_mem_unitaryGroup
          (graphAccessibleSubalgebra cycle4ConnectivityGraph)
          (graphAccessibleSubalgebra_le_su cycle4ConnectivityGraph)
          ⟨H_logical_CNOT, H_logical_CNOT_mem_su⟩).1).card := by
  rw [cycle4_compiledHamiltonian_eq_H_naive_CNOT, card_pauli4Support_H_SWAP_24,
    card_pauli4Support_H_naive_CNOT]; decide

end Papers.arxiv_2604_25042
end
