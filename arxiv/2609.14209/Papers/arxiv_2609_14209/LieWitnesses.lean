module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Chehade, Andrew Vlasic, Rebekah
   Herrman, Rick Mukherjee, "Pauli Supported Invariants for Periodic Graphs-Derived
   Hamiltonians", arXiv:2609.14209 (v1), https://arxiv.org/abs/2609.14209. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14209.LieStructure
public import TauCeti.Algebra.Lie.Sl2.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Concrete Lie-Algebraic Witnesses for Pauli Root Sets and Cartan Structures

This module supplies concrete non-degenerate intended-domain witnesses complementing
`Papers.arxiv_2609_14209.LieStructure` under standard Lean axioms:

- **Witness A ($K_2$ root-set equivariance)**: the non-identity bit-flip permutation
  `bitNotPermOne` intertwines the $1$-hop Pauli root sets and Lie-algebraic Cartan structures of
  the two-vertex complete graph $K_2$ (`witness_graph_cartan_equivariance_top_finTwo`),
- **Witness B ($\mathfrak{su}(2) \otimes I$ Cartan & KAK equivariance)**: distinct non-abelian
  two-qubit subalgebras `su2LeftLieAlg` and `su2RightLieAlg` equipped with an explicit Cartan
  involution `Ad_{Z \otimes I}`, maximal abelian subspace `su2LeftA`, Z-Y-Z Euler-angle KAK
  factorization `isKAKDecomposition_su2Left`, and qubit SWAP equivariance
  (`witness_su2_swap_cartan_kak_equivariance`),
- **Witness C ($\mathfrak{sl}_2(\mathbb{R})$ diagonalizable Cartan subalgebra)**: concrete
  nontrivial `IsDiagCartanSubalgebra` instantiation on `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`
  via `TauCeti.slFinTwoBasis`, bridging to `LieSubalgebra.IsCartanSubalgebra` and automorphism
  transport (`witness_sl2_cartanSubalgebra`).
-/

public section

namespace Papers.arxiv_2609_14209

open scoped BigOperators Matrix MatrixGroups Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem real_smul_matrix_eq_ofReal {N : Type*} (r : ℝ) (X : Matrix N N ℂ) :
    r • X = (r : ℂ) • X := by
  ext i j; simp [Complex.real_smul]

/-! ### 1. Matrix Exponential of Involutive Anti-Hermitian Generators -/

private theorem exp_smul_I_of_sq_eq_one {N : Type*} [Fintype N] [DecidableEq N]
    {P : Matrix N N ℂ} (hP : P * P = 1) (θ : ℝ) :
    NormedSpace.exp (θ • (Complex.I • P)) =
      (Real.cos θ : ℂ) • (1 : Matrix N N ℂ) + ((Real.sin θ : ℂ) * Complex.I) • P := by
  have hpow (k : ℕ) : (θ • (Complex.I • P)) ^ (2 * k) = ((-1 : ℂ) ^ k * (θ : ℂ) ^ (2 * k)) • 1 ∧
      (θ • (Complex.I • P)) ^ (2 * k + 1) =
        ((-1 : ℂ) ^ k * (θ : ℂ) ^ (2 * k + 1) * Complex.I) • P := by
    induction k with
    | zero =>
      refine ⟨by simp, by rw [pow_one, real_smul_matrix_eq_ofReal, smul_smul]; simp⟩
    | succ k ih =>
      have hA : θ • (Complex.I • P) = ((θ : ℂ) * Complex.I) • P := by
        rw [real_smul_matrix_eq_ofReal, smul_smul]
      have hsq : (θ • (Complex.I • P)) * (θ • (Complex.I • P)) = (-(θ : ℂ) ^ 2) • 1 := by
        rw [hA, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP]
        congr 1; linear_combination (θ : ℂ) ^ 2 * Complex.I_mul_I
      refine ⟨?_, ?_⟩
      · rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, pow_two, ih.1, hsq,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        congr 1; ring
      · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, pow_two, ih.2, hsq,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
        congr 1; ring
  have hcos : HasSum (fun k : ℕ ↦ ((-1 : ℂ) ^ k * (θ : ℂ) ^ (2 * k) / ((2 * k).factorial : ℂ)) •
      (1 : Matrix N N ℂ)) ((Real.cos θ : ℂ) • (1 : Matrix N N ℂ)) := by
    simpa [Complex.ofReal_cos] using (Complex.hasSum_cos (θ : ℂ)).smul_const (1 : Matrix N N ℂ)
  have hsin : HasSum (fun k : ℕ ↦
      ((-1 : ℂ) ^ k * (θ : ℂ) ^ (2 * k + 1) * Complex.I / ((2 * k + 1).factorial : ℂ)) • P)
      (((Real.sin θ : ℂ) * Complex.I) • P) := by
    have h := ((Complex.hasSum_sin (θ : ℂ)).mul_right Complex.I).smul_const P
    rw [← Complex.ofReal_sin] at h
    exact h.congr_fun fun k ↦ by congr 1; ring
  have hsum : HasSum (fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ • (θ • (Complex.I • P)) ^ m)
      ((Real.cos θ : ℂ) • (1 : Matrix N N ℂ) + ((Real.sin θ : ℂ) * Complex.I) • P) :=
    HasSum.even_add_odd
      (hcos.congr_fun fun k ↦ by rw [(hpow k).1, smul_smul, div_eq_inv_mul])
      (hsin.congr_fun fun k ↦ by rw [(hpow k).2, smul_smul, div_eq_inv_mul])
  rw [NormedSpace.exp_eq_tsum ℂ]; exact hsum.tsum_eq

/-! ### 2. Witness A: Two-Vertex Complete Graph $K_2$ Root-Set Equivariance -/

section WitnessK2

/-- Non-identity one-qubit bit-flip permutation swapping `false` and `true` on `Fin 1 → Bool`. -/
def bitNotPermOne : Equiv.Perm (Fin 1 → Bool) where
  toFun a i := !(a i)
  invFun a i := !(a i)
  left_inv a := funext fun i ↦ Bool.not_not (a i)
  right_inv a := funext fun i ↦ Bool.not_not (a i)

/-- `bitNotPermOne` is a genuinely non-identity permutation on `Fin 1 → Bool`. -/
theorem bitNotPermOne_ne_one : bitNotPermOne ≠ 1 := fun h ↦ by
  have h1 := congrFun (congrFun (congrArg DFunLike.coe h) (fun _ ↦ false)) 0
  simp [bitNotPermOne] at h1

/-- The permutation matrix `permMatrixUnitary bitNotPermOne` equals the one-qubit Pauli-$X$
matrix `pauliNMat 0 (fun _ ↦ true) (fun _ ↦ false)`. -/
theorem coe_permMatrixUnitary_bitNotPermOne :
    (permMatrixUnitary bitNotPermOne : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      QuantumInformation.pauliNMat (n := 1) 0 (fun _ ↦ true) (fun _ ↦ false) := by
  ext a b
  rw [coe_permMatrixUnitary, QuantumInformation.pauliNMat_def,
    show (Finset.univ : Finset (Fin 1)) = {0} by decide, Finset.prod_singleton,
    QuantumInformation.pauliPhase_zero, one_mul, QuantumInformation.pauliBitMat_true_false,
    QuantumInformation.pauliXMatC_apply]
  change (Equiv.toPEquiv bitNotPermOne).toMatrix a b = _
  rw [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hmem : b ∈ Option.some (bitNotPermOne a) ↔ a 0 = !(b 0) := by
    simp only [Option.mem_def, Option.some.injEq]
    refine ⟨fun h ↦ by rw [← h]; exact (Bool.not_not (a 0)).symm, fun h ↦ funext fun i ↦ ?_⟩
    fin_cases i; dsimp [bitNotPermOne]; rw [h, Bool.not_not]
  by_cases h0 : a 0 = !(b 0)
  · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd (hmem.mpr h0) hc)]
    cases ha0 : a 0 <;> cases hb0 : b 0 <;> simp [ha0, hb0, finTwoEquiv] at h0 ⊢
  · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd (hmem.mp hc) h0)]
    cases ha0 : a 0 <;> cases hb0 : b 0 <;> simp [ha0, hb0, finTwoEquiv] at h0 ⊢

/-- Witness A (Graph root-set equivariance): on $K_2$ (`⊤ : SimpleGraph (Fin 2)`), the non-identity
Pauli-$X$ permutation `bitNotPermOne` intertwines the $1$-hop Pauli root generators at `0` and `1`.
-/
theorem skewPauliGenerators_top_finTwo_bitNotPermOne
    (hf₀ : (hopBall (⊤ : SimpleGraph (Fin 2)) 1 0).Finite)
    (hf₁ : (hopBall (⊤ : SimpleGraph (Fin 2)) 1 1).Finite) :
    skewPauliGenerators (localRootSetAt (⊤ : SimpleGraph (Fin 2)) 1 1 hf₁ 1) =
      unitaryConjSet (permMatrixUnitary bitNotPermOne)
        (skewPauliGenerators (localRootSetAt (⊤ : SimpleGraph (Fin 2)) 1 0 hf₀ 1)) := by
  rw [localRootSetAt_top_finTwo_one 0 hf₀, localRootSetAt_top_finTwo_one 1 hf₁]
  ext M; rw [mem_skewPauliGenerators_iff, mem_unitaryConjSet_iff]
  simp only [Finset.mem_singleton, exists_eq_left, mem_skewPauliGenerators_iff]
  have hconj : unitaryConj (permMatrixUnitary bitNotPermOne)
        (Complex.I • QuantumInformation.pauliNMat (n := 1) 0 (fun _ ↦ true) (fun _ ↦ false)) =
      Complex.I • QuantumInformation.pauliNMat (n := 1) 0 (fun _ ↦ true) (fun _ ↦ false) := by
    rw [unitaryConj_def, coe_permMatrixUnitary_bitNotPermOne,
      (QuantumInformation.pauliNMat_zero_isHermitian (n := 1) _ _).eq, Matrix.mul_smul,
      Matrix.smul_mul, QuantumInformation.pauliNMat_zero_mul_self, Matrix.one_mul]
  exact ⟨by rintro rfl; exact ⟨_, rfl, hconj⟩, by rintro ⟨_, rfl, rfl⟩; exact hconj.symm⟩

/-- Direct instantiation of `theorem_cartan_equivariance` on $K_2$ with `bitNotPermOne`. -/
theorem witness_graph_cartan_equivariance_top_finTwo
    (hf₀ : (hopBall (⊤ : SimpleGraph (Fin 2)) 1 0).Finite)
    (hf₁ : (hopBall (⊤ : SimpleGraph (Fin 2)) 1 1).Finite) :
    let hEq := skewPauliGenerators_top_finTwo_bitNotPermOne hf₀ hf₁
    let θ : rootLieAlgebra (⊤ : SimpleGraph (Fin 2)) 1 0 hf₀ 1 ≃ₗ⁅ℝ⁆
        rootLieAlgebra (⊤ : SimpleGraph (Fin 2)) 1 0 hf₀ 1 := LieEquiv.refl
    let e := rootLieAlgebraEquiv bitNotPermOne hEq
    ((rootLieAlgebra (⊤ : SimpleGraph (Fin 2)) 1 1 hf₁ 1 : Set _) =
      unitaryConjSet (permMatrixUnitary bitNotPermOne)
        (rootLieAlgebra (⊤ : SimpleGraph (Fin 2)) 1 0 hf₀ 1 : Set _)) ∧
    IsCartanDecomposition (θ.toLieHom.fixedSubalgebra.map e.toLieHom)
      (θ.antiFixedSubmodule.map e.toLinearMap) (e.symm.trans (θ.trans e)) := by
  dsimp only
  have hres := theorem_cartan_equivariance (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))
    1 0 1 hf₀ hf₁ 1 bitNotPermOne (skewPauliGenerators_top_finTwo_bitNotPermOne hf₀ hf₁) _ _ _
    (isCartanDecomposition_of_isInvolutive (LieEquiv.isInvolutive_refl (R := ℝ)
      (L := rootLieAlgebra (⊤ : SimpleGraph (Fin 2)) 1 0 hf₀ 1))
      (isUnit_iff_ne_zero.mpr two_ne_zero))
  exact ⟨hres.1, hres.2.1⟩

end WitnessK2

/-! ### 3. Witness B: Two-Qubit $\mathfrak{su}(2) \otimes I$, Cartan + KAK + Qubit SWAP -/

section WitnessSU2Swap

/-- Two-qubit SWAP permutation exchanging qubit `0` and qubit `1` on `Fin 2 → Bool`. -/
def qubitSwap : Equiv.Perm (Fin 2 → Bool) where
  toFun b := ![b 1, b 0]
  invFun b := ![b 1, b 0]
  left_inv b := funext fun i ↦ by fin_cases i <;> rfl
  right_inv b := funext fun i ↦ by fin_cases i <;> rfl

/-- `qubitSwap` is a genuinely non-identity permutation on `Fin 2 → Bool`. -/
theorem qubitSwap_ne_one : qubitSwap ≠ 1 := fun h ↦ by
  have h1 := congrFun (congrFun (congrArg DFunLike.coe h) ![true, false]) 0
  simp [qubitSwap] at h1

private theorem unitaryConj_qubitSwap_pauliNMat (x₀ z₀ x₁ z₁ : Bool) :
    unitaryConj (permMatrixUnitary qubitSwap)
        (QuantumInformation.pauliNMat (n := 2) 0 ![x₀, x₁] ![z₀, z₁]) =
      QuantumInformation.pauliNMat (n := 2) 0 ![x₁, x₀] ![z₁, z₀] := by
  have hswap_inv : qubitSwap⁻¹ = qubitSwap := by ext c i; fin_cases i <;> rfl
  rw [unitaryConj_def, coe_permMatrixUnitary, Matrix.conjTranspose_permMatrix, hswap_inv]
  change (qubitSwap.toPEquiv.toMatrix *
      QuantumInformation.pauliNMat (n := 2) 0 ![x₀, x₁] ![z₀, z₁]) *
      qubitSwap.toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    show qubitSwap.symm = qubitSwap from rfl]
  ext a b
  have ha0 : qubitSwap a 0 = a 1 := rfl; have ha1 : qubitSwap a 1 = a 0 := rfl
  have hb0 : qubitSwap b 0 = b 1 := rfl; have hb1 : qubitSwap b 1 = b 0 := rfl
  simp only [Matrix.submatrix_apply, id_eq, QuantumInformation.pauliNMat_def,
    QuantumInformation.pauliPhase_zero, one_mul, Fin.prod_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, ha0, ha1, hb0, hb1]; ring

private noncomputable abbrev pauliXI : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  QuantumInformation.pauliNMat (n := 2) 0 ![true, false] ![false, false]
private noncomputable abbrev pauliYI : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  QuantumInformation.pauliNMat (n := 2) 0 ![true, false] ![true, false]
private noncomputable abbrev pauliZI : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  QuantumInformation.pauliNMat (n := 2) 0 ![false, false] ![true, false]

/-- Skew-Hermitian left-qubit generator $i(X \otimes I)$. -/
noncomputable def su2LeftX : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := Complex.I • pauliXI
/-- Skew-Hermitian left-qubit generator $i(Y \otimes I)$. -/
noncomputable def su2LeftY : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := Complex.I • pauliYI
/-- Skew-Hermitian left-qubit generator $i(Z \otimes I)$. -/
noncomputable def su2LeftZ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := Complex.I • pauliZI
/-- Skew-Hermitian right-qubit generator $i(I \otimes X)$. -/
noncomputable def su2RightX : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  Complex.I • QuantumInformation.pauliNMat (n := 2) 0 ![false, true] ![false, false]
/-- Skew-Hermitian right-qubit generator $i(I \otimes Z)$. -/
noncomputable def su2RightZ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  Complex.I • QuantumInformation.pauliNMat (n := 2) 0 ![false, false] ![false, true]

/-- Left-qubit generator set $S = \{i(X \otimes I), i(Z \otimes I)\} \subseteq \mathfrak{u}(4)$. -/
noncomputable def su2LeftGenSet : Set (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :=
  {su2LeftX, su2LeftZ}
/-- Right-qubit generator set $\overline{S} = \{i(I \otimes X), i(I \otimes Z)\}$. -/
noncomputable def su2RightGenSet : Set (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :=
  {su2RightX, su2RightZ}

/-- Real Lie subalgebra $\mathfrak{g} = \mathfrak{su}(2) \otimes I$ generated by `su2LeftGenSet`. -/
noncomputable def su2LeftLieAlg : LieSubalgebra ℝ (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :=
  LieSubalgebra.lieSpan ℝ (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) su2LeftGenSet
/-- Real Lie subalgebra $\overline{\mathfrak{g}} = I \otimes \mathfrak{su}(2)$ generated by
`su2RightGenSet`. -/
noncomputable def su2RightLieAlg : LieSubalgebra ℝ (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :=
  LieSubalgebra.lieSpan ℝ (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) su2RightGenSet

/-- Every generator in `su2LeftGenSet` lies in $\mathfrak{u}(4)$. -/
theorem su2LeftGenSet_subset_u :
    su2LeftGenSet ⊆ (LieAlgebra.Unitary.u (Fin 2 → Bool) : Set _) := by
  rintro M (rfl | rfl) <;> exact QuantumInformation.I_smul_pauliNMat_mem_u _ _

/-- Conjugation by `permMatrixUnitary qubitSwap` maps `su2LeftGenSet` onto `su2RightGenSet`. -/
theorem su2RightGenSet_eq_unitaryConjSet :
    su2RightGenSet = unitaryConjSet (permMatrixUnitary qubitSwap) su2LeftGenSet := by
  have hX : unitaryConj (permMatrixUnitary qubitSwap) su2LeftX = su2RightX := by
    rw [su2LeftX, su2RightX, unitaryConj_def, Matrix.mul_smul, Matrix.smul_mul, ← unitaryConj_def,
      unitaryConj_qubitSwap_pauliNMat]
  have hZ : unitaryConj (permMatrixUnitary qubitSwap) su2LeftZ = su2RightZ := by
    rw [su2LeftZ, su2RightZ, unitaryConj_def, Matrix.mul_smul, Matrix.smul_mul, ← unitaryConj_def,
      unitaryConj_qubitSwap_pauliNMat]
  ext M; simp only [su2RightGenSet, su2LeftGenSet, mem_unitaryConjSet_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨by rintro (rfl | rfl); exacts [⟨su2LeftX, Or.inl rfl, hX⟩, ⟨su2LeftZ, Or.inr rfl, hZ⟩],
    by rintro ⟨N, rfl | rfl, rfl⟩; exacts [Or.inl hX, Or.inr hZ]⟩

private theorem pauliNMat_left_mul (x₁ z₁ x₂ z₂ : Bool) :
    QuantumInformation.pauliNMat (n := 2) 0 ![x₁, false] ![z₁, false] *
      QuantumInformation.pauliNMat (n := 2) 0 ![x₂, false] ![z₂, false] =
      QuantumInformation.pauliPhase (QuantumInformation.pauliMulPhase x₁ z₁ x₂ z₂) •
        QuantumInformation.pauliNMat (n := 2) 0 ![xor x₁ x₂, false] ![xor z₁ z₂, false] := by
  rw [QuantumInformation.pauliNMat_mul, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    QuantumInformation.pauliMulPhase_false_false_left, zero_add, add_zero]
  rw [show (fun i : Fin 2 ↦ xor (![x₁, false] i) (![x₂, false] i)) = ![xor x₁ x₂, false] by
        ext i; fin_cases i <;> simp,
      show (fun i : Fin 2 ↦ xor (![z₁, false] i) (![z₂, false] i)) = ![xor z₁ z₂, false] by
        ext i; fin_cases i <;> simp]
  ext a b; simp [QuantumInformation.pauliNMat_def]

private theorem pauliXI_mul_pauliZI : pauliXI * pauliZI = -Complex.I • pauliYI := by
  rw [pauliNMat_left_mul]; simp
private theorem pauliZI_mul_pauliXI : pauliZI * pauliXI = Complex.I • pauliYI := by
  rw [pauliNMat_left_mul]; simp
private theorem pauliXI_mul_pauliYI : pauliXI * pauliYI = Complex.I • pauliZI := by
  rw [pauliNMat_left_mul]; simp
private theorem pauliYI_mul_pauliXI : pauliYI * pauliXI = -Complex.I • pauliZI := by
  rw [pauliNMat_left_mul]; simp
private theorem pauliYI_mul_pauliZI : pauliYI * pauliZI = Complex.I • pauliXI := by
  rw [pauliNMat_left_mul]; simp
private theorem pauliZI_mul_pauliYI : pauliZI * pauliYI = -Complex.I • pauliXI := by
  rw [pauliNMat_left_mul]; simp

private theorem lie_I_smul_eq {A B C : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ}
    (hAB : A * B = -Complex.I • C) (hBA : B * A = Complex.I • C) :
    ⁅Complex.I • A, Complex.I • B⁆ = (2 : ℝ) • (Complex.I • C) := by
  change (Complex.I • A) * (Complex.I • B) - (Complex.I • B) * (Complex.I • A) = _
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hAB, hBA, Complex.I_mul_I, real_smul_matrix_eq_ofReal]
  ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring

private theorem lie_su2LeftX_su2LeftZ : ⁅su2LeftX, su2LeftZ⁆ = (2 : ℝ) • su2LeftY :=
  lie_I_smul_eq pauliXI_mul_pauliZI pauliZI_mul_pauliXI
private theorem lie_su2LeftY_su2LeftX : ⁅su2LeftY, su2LeftX⁆ = (2 : ℝ) • su2LeftZ :=
  lie_I_smul_eq pauliYI_mul_pauliXI pauliXI_mul_pauliYI
private theorem lie_su2LeftZ_su2LeftY : ⁅su2LeftZ, su2LeftY⁆ = (2 : ℝ) • su2LeftX :=
  lie_I_smul_eq pauliZI_mul_pauliYI pauliYI_mul_pauliZI

private theorem pauliNCoeff_su2Left_combo (rx ry rz : ℝ) (x z : Fin 2 → Bool) :
    QuantumInformation.pauliNCoeff (rx • su2LeftX + ry • su2LeftY + rz • su2LeftZ) x z =
      (rx : ℂ) * Complex.I *
          (if (![true, false] : Fin 2 → Bool) = x ∧ (![false, false] : Fin 2 → Bool) = z
            then 1 else 0) +
        (ry : ℂ) * Complex.I *
          (if (![true, false] : Fin 2 → Bool) = x ∧ (![true, false] : Fin 2 → Bool) = z
            then 1 else 0) +
        (rz : ℂ) * Complex.I *
          (if (![false, false] : Fin 2 → Bool) = x ∧ (![true, false] : Fin 2 → Bool) = z
            then 1 else 0) := by
  rw [real_smul_matrix_eq_ofReal, real_smul_matrix_eq_ofReal, real_smul_matrix_eq_ofReal,
    su2LeftX, su2LeftY, su2LeftZ, smul_smul, smul_smul, smul_smul,
    QuantumInformation.pauliNCoeff_add, QuantumInformation.pauliNCoeff_add,
    QuantumInformation.pauliNCoeff_smul, QuantumInformation.pauliNCoeff_smul,
    QuantumInformation.pauliNCoeff_smul, QuantumInformation.pauliNCoeff_pauliNMat,
    QuantumInformation.pauliNCoeff_pauliNMat, QuantumInformation.pauliNCoeff_pauliNMat]

private theorem su2Left_combo_eq_zero_iff (rx ry rz : ℝ) :
    rx • su2LeftX + ry • su2LeftY + rz • su2LeftZ = 0 ↔ rx = 0 ∧ ry = 0 ∧ rz = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; simp⟩
  have hx := congrArg (fun M ↦ QuantumInformation.pauliNCoeff M ![true, false] ![false, false]) h
  have hy := congrArg (fun M ↦ QuantumInformation.pauliNCoeff M ![true, false] ![true, false]) h
  have hz := congrArg (fun M ↦ QuantumInformation.pauliNCoeff M ![false, false] ![true, false]) h
  rw [pauliNCoeff_su2Left_combo, QuantumInformation.pauliNCoeff_zero] at hx hy hz
  have hneq_ft : (![false, false] : Fin 2 → Bool) ≠ ![true, false] := fun hc ↦ by
    have := congrFun hc 0; simp at this
  simp only [and_self, ite_true, hneq_ft, hneq_ft.symm, and_false, false_and, ite_false,
    mul_one, mul_zero, add_zero, zero_add] at hx hy hz
  exact ⟨Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right Complex.I_ne_zero),
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right Complex.I_ne_zero),
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right Complex.I_ne_zero)⟩

/-- `su2LeftLieAlg` is genuinely non-abelian: $[i(X \otimes I), i(Z \otimes I)] = 2 i(Y \otimes I)
\ne 0$. -/
theorem not_isLieAbelian_su2LeftLieAlg : ¬ IsLieAbelian su2LeftLieAlg := fun hab ↦ by
  have hval : ⁅su2LeftX, su2LeftZ⁆ = 0 := congrArg Subtype.val
    (hab.trivial ⟨su2LeftX, LieSubalgebra.subset_lieSpan (Or.inl rfl)⟩
      ⟨su2LeftZ, LieSubalgebra.subset_lieSpan (Or.inr rfl)⟩)
  rw [lie_su2LeftX_su2LeftZ] at hval
  have h2 := (su2Left_combo_eq_zero_iff 0 2 0).mp (by simpa using hval)
  norm_num at h2

/-- Exact 3-dimensional real basis characterization of `su2LeftLieAlg`. -/
theorem mem_su2LeftLieAlg_iff (M : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :
    M ∈ su2LeftLieAlg ↔ ∃ rx ry rz : ℝ, M = rx • su2LeftX + ry • su2LeftY + rz • su2LeftZ := by
  have hX_mem : su2LeftX ∈ su2LeftLieAlg := LieSubalgebra.subset_lieSpan (Or.inl rfl)
  have hZ_mem : su2LeftZ ∈ su2LeftLieAlg := LieSubalgebra.subset_lieSpan (Or.inr rfl)
  have hY_mem : su2LeftY ∈ su2LeftLieAlg := by
    have hinv := su2LeftLieAlg.smul_mem (2 : ℝ)⁻¹
      (lie_su2LeftX_su2LeftZ ▸ su2LeftLieAlg.lie_mem hX_mem hZ_mem)
    rwa [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul] at hinv
  refine ⟨fun hM ↦ ?_, fun ⟨rx, ry, rz, h⟩ ↦ h ▸ su2LeftLieAlg.add_mem
    (su2LeftLieAlg.add_mem (su2LeftLieAlg.smul_mem rx hX_mem) (su2LeftLieAlg.smul_mem ry hY_mem))
    (su2LeftLieAlg.smul_mem rz hZ_mem)⟩
  let W : LieSubalgebra ℝ (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :=
    { carrier := {A | ∃ rx ry rz : ℝ, A = rx • su2LeftX + ry • su2LeftY + rz • su2LeftZ}
      add_mem' := by rintro _ _ ⟨x₁, y₁, z₁, rfl⟩ ⟨x₂, y₂, z₂, rfl⟩
                     exact ⟨x₁ + x₂, y₁ + y₂, z₁ + z₂, by simp only [add_smul]; abel⟩
      zero_mem' := ⟨0, 0, 0, by simp⟩
      smul_mem' := by rintro r _ ⟨x, y, z, rfl⟩
                      exact ⟨r * x, r * y, r * z, by simp only [mul_smul, smul_add]⟩
      lie_mem' := by
        rintro _ _ ⟨x₁, y₁, z₁, rfl⟩ ⟨x₂, y₂, z₂, rfl⟩
        refine ⟨2 * (z₁ * y₂ - y₁ * z₂), 2 * (x₁ * z₂ - z₁ * x₂), 2 * (y₁ * x₂ - x₁ * y₂), ?_⟩
        have hZX : ⁅su2LeftZ, su2LeftX⁆ = (-2 : ℝ) • su2LeftY := by
          rw [← lie_skew su2LeftZ su2LeftX, lie_su2LeftX_su2LeftZ, neg_smul]
        have hXY : ⁅su2LeftX, su2LeftY⁆ = (-2 : ℝ) • su2LeftZ := by
          rw [← lie_skew su2LeftX su2LeftY, lie_su2LeftY_su2LeftX, neg_smul]
        have hYZ : ⁅su2LeftY, su2LeftZ⁆ = (-2 : ℝ) • su2LeftX := by
          rw [← lie_skew su2LeftY su2LeftZ, lie_su2LeftZ_su2LeftY, neg_smul]
        simp only [lie_add, add_lie, lie_smul, smul_lie, lie_self, smul_zero, add_zero, zero_add,
          lie_su2LeftX_su2LeftZ, hZX, lie_su2LeftY_su2LeftX, hXY, lie_su2LeftZ_su2LeftY, hYZ,
          smul_smul]
        ext a b
        simp only [real_smul_matrix_eq_ofReal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring }
  exact (LieSubalgebra.lieSpan_le.mpr (by
    rintro A (rfl | rfl); exacts [⟨1, 0, 0, by simp⟩, ⟨0, 0, 1, by simp⟩]) : su2LeftLieAlg ≤ W) hM

/-- `su2LeftLieAlg` ($\mathfrak{su}(2) \otimes I$) and `su2RightLieAlg` ($I \otimes
\mathfrak{su}(2)$) are genuinely distinct subalgebras of $\mathfrak{u}(4)$. -/
theorem su2LeftLieAlg_ne_su2RightLieAlg : su2LeftLieAlg ≠ su2RightLieAlg := fun hEq ↦ by
  obtain ⟨rx, ry, rz, hcombo⟩ :=
    (mem_su2LeftLieAlg_iff su2RightX).mp (hEq ▸ LieSubalgebra.subset_lieSpan (Or.inl rfl))
  have hc := congrArg (fun M ↦ QuantumInformation.pauliNCoeff M ![false, true] ![false, false])
    hcombo
  rw [su2RightX, QuantumInformation.pauliNCoeff_smul, QuantumInformation.pauliNCoeff_pauliNMat,
    pauliNCoeff_su2Left_combo] at hc
  have hne1 : (![true, false] : Fin 2 → Bool) ≠ ![false, true] := fun h ↦ by
    have := congrFun h 0; simp at this
  have hne2 : (![false, false] : Fin 2 → Bool) ≠ ![false, true] := fun h ↦ by
    have := congrFun h 1; simp at this
  simp only [and_self, ite_true, mul_one, hne1, hne2, false_and, ite_false, mul_zero,
    add_zero] at hc
  exact Complex.I_ne_zero hc

private theorem unitaryConj_pauliSiteZ_su2Left (rx ry rz : ℝ) :
    unitaryConj (QuantumInformation.pauliSiteZ (n := 2) 0)
        (rx • su2LeftX + ry • su2LeftY + rz • su2LeftZ) =
      (-rx) • su2LeftX + (-ry) • su2LeftY + rz • su2LeftZ := by
  have hsite :
      ((QuantumInformation.pauliSiteZ (n := 2) 0 : Matrix.unitaryGroup (Fin 2 → Bool) ℂ) :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) = pauliZI := by
    rw [QuantumInformation.pauliSiteZ_def, QuantumInformation.coe_pauliNUnitary,
      show Function.update (fun _ : Fin 2 ↦ false) 0 true = ![true, false] by
        ext i; fin_cases i <;> simp,
      show (fun _ : Fin 2 ↦ false) = ![false, false] by ext i; fin_cases i <;> simp]
  have hZ_herm : pauliZIᴴ = pauliZI := (QuantumInformation.pauliNMat_zero_isHermitian _ _).eq
  have hZX : unitaryConj (QuantumInformation.pauliSiteZ (n := 2) 0) su2LeftX = -su2LeftX := by
    rw [unitaryConj_def, hsite, hZ_herm, su2LeftX, Matrix.mul_smul, Matrix.smul_mul,
      pauliZI_mul_pauliXI, Matrix.smul_mul, pauliYI_mul_pauliZI, smul_smul, smul_smul,
      Complex.I_mul_I]; ext a b; simp
  have hZY : unitaryConj (QuantumInformation.pauliSiteZ (n := 2) 0) su2LeftY = -su2LeftY := by
    rw [unitaryConj_def, hsite, hZ_herm, su2LeftY, Matrix.mul_smul, Matrix.smul_mul,
      pauliZI_mul_pauliYI, Matrix.smul_mul, pauliXI_mul_pauliZI, smul_smul, smul_smul]
    ext a b; simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, neg_mul, mul_neg,
      Complex.I_mul_I]; ring
  have hZZ : unitaryConj (QuantumInformation.pauliSiteZ (n := 2) 0) su2LeftZ = su2LeftZ := by
    rw [unitaryConj_def, hsite, hZ_herm, su2LeftZ, Matrix.mul_smul, Matrix.smul_mul,
      QuantumInformation.pauliNMat_zero_mul_self, Matrix.one_mul]
  rw [← unitaryAdMatrix_apply (QuantumInformation.pauliSiteZ (n := 2) 0),
    map_add, map_add, map_smul, map_smul, map_smul]
  simp only [unitaryAdMatrix_apply, hZX, hZY, hZZ, smul_neg, neg_smul]

/-- Cartan involution $\theta = \mathrm{Ad}_{Z \otimes I}$ on `su2LeftLieAlg` ($\mathfrak{su}(2)
\otimes I$), fixing $i(Z \otimes I)$ and negating $i(X \otimes I)$ and $i(Y \otimes I)$. -/
noncomputable def su2LeftCartanInvolution : su2LeftLieAlg ≃ₗ⁅ℝ⁆ su2LeftLieAlg :=
  let f : su2LeftLieAlg → su2LeftLieAlg := fun M ↦
    ⟨unitaryConj (QuantumInformation.pauliSiteZ (n := 2) 0) M.1, by
      obtain ⟨rx, ry, rz, hM⟩ := (mem_su2LeftLieAlg_iff M.1).mp M.2
      rw [hM, unitaryConj_pauliSiteZ_su2Left]
      exact (mem_su2LeftLieAlg_iff _).mpr ⟨-rx, -ry, rz, rfl⟩⟩
  have hinv : ∀ M, f (f M) = M := fun M ↦ Subtype.ext <| by
    obtain ⟨rx, ry, rz, hM⟩ := (mem_su2LeftLieAlg_iff M.1).mp M.2
    dsimp only [f]; rw [hM, unitaryConj_pauliSiteZ_su2Left, unitaryConj_pauliSiteZ_su2Left,
      neg_neg, neg_neg]
  { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv
    map_add' := fun M₁ M₂ ↦ Subtype.ext <| by
      change unitaryConj _ (M₁.1 + M₂.1) = unitaryConj _ M₁.1 + unitaryConj _ M₂.1
      simp only [← unitaryAdMatrix_apply, map_add]
    map_smul' := fun r M ↦ Subtype.ext <| by
      change unitaryConj _ (r • M.1) = r • unitaryConj _ M.1
      simp only [← unitaryAdMatrix_apply, map_smul]
    map_lie' := fun {M₁ M₂} ↦ Subtype.ext <| by
      change unitaryConj _ ⁅M₁.1, M₂.1⁆ = ⁅unitaryConj _ M₁.1, unitaryConj _ M₂.1⁆
      simp only [← unitaryAdMatrix_apply, LieEquiv.map_lie] }

/-- `su2LeftCartanInvolution` is an involutive Lie algebra automorphism. -/
theorem isInvolutive_su2LeftCartanInvolution : su2LeftCartanInvolution.IsInvolutive :=
  su2LeftCartanInvolution.left_inv

/-- Fixed subalgebra $\mathfrak{k} = \mathbb{R} \cdot i(Z \otimes I)$ of `su2LeftCartanInvolution`.
-/
noncomputable def su2LeftK : LieSubalgebra ℝ su2LeftLieAlg :=
  su2LeftCartanInvolution.toLieHom.fixedSubalgebra

/-- Anti-fixed subspace $\mathfrak{p} = \mathrm{span}_{\mathbb{R}}\{i(X \otimes I), i(Y \otimes
I)\}$ of `su2LeftCartanInvolution`. -/
noncomputable def su2LeftP : Submodule ℝ su2LeftLieAlg :=
  su2LeftCartanInvolution.antiFixedSubmodule

/-- `(su2LeftK, su2LeftP, su2LeftCartanInvolution)` is a Cartan decomposition of `su2LeftLieAlg`. -/
theorem isCartanDecomposition_su2Left :
    IsCartanDecomposition su2LeftK su2LeftP su2LeftCartanInvolution :=
  isCartanDecomposition_of_isInvolutive isInvolutive_su2LeftCartanInvolution
    (isUnit_iff_ne_zero.mpr two_ne_zero)

private theorem mem_su2LeftK_iff (M : su2LeftLieAlg) :
    M ∈ su2LeftK ↔ ∃ rz : ℝ, M.1 = rz • su2LeftZ := by
  rw [su2LeftK, LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom, Subtype.ext_iff]
  change unitaryConj (QuantumInformation.pauliSiteZ (n := 2) 0) M.1 = M.1 ↔ _
  refine ⟨fun h ↦ ?_, fun ⟨rz, hrz⟩ ↦ by
    rw [hrz, show rz • su2LeftZ = (0 : ℝ) • su2LeftX + (0 : ℝ) • su2LeftY + rz • su2LeftZ by simp,
      unitaryConj_pauliSiteZ_su2Left, neg_zero]⟩
  obtain ⟨rx, ry, rz, hM⟩ := (mem_su2LeftLieAlg_iff M.1).mp M.2
  rw [hM, unitaryConj_pauliSiteZ_su2Left] at h
  have h0 : ((-2 * rx) : ℝ) • su2LeftX + ((-2 * ry) : ℝ) • su2LeftY + (0 : ℝ) • su2LeftZ = 0 := by
    ext a b; have hab := congrFun (congrFun h a) b
    simp only [real_smul_matrix_eq_ofReal, Matrix.add_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul] at hab ⊢; push_cast at hab ⊢; linear_combination hab
  obtain ⟨hx, hy, _⟩ := (su2Left_combo_eq_zero_iff _ _ _).mp h0
  exact ⟨rz, by simp [hM, show rx = 0 by linarith, show ry = 0 by linarith]⟩

private theorem mem_su2LeftP_iff (M : su2LeftLieAlg) :
    M ∈ su2LeftP ↔ ∃ rx ry : ℝ, M.1 = rx • su2LeftX + ry • su2LeftY := by
  rw [su2LeftP, LieEquiv.mem_antiFixedSubmodule_iff, Subtype.ext_iff]
  change unitaryConj (QuantumInformation.pauliSiteZ (n := 2) 0) M.1 = -M.1 ↔ _
  refine ⟨fun h ↦ ?_, fun ⟨rx, ry, hxy⟩ ↦ by
    rw [hxy, show rx • su2LeftX + ry • su2LeftY =
        rx • su2LeftX + ry • su2LeftY + (0 : ℝ) • su2LeftZ by simp, unitaryConj_pauliSiteZ_su2Left]
    ext a b; simp [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul]; ring⟩
  obtain ⟨rx, ry, rz, hM⟩ := (mem_su2LeftLieAlg_iff M.1).mp M.2
  rw [hM, unitaryConj_pauliSiteZ_su2Left] at h
  have h0 : (0 : ℝ) • su2LeftX + (0 : ℝ) • su2LeftY + ((2 * rz) : ℝ) • su2LeftZ = 0 := by
    ext a b; have hab := congrFun (congrFun h a) b
    simp only [real_smul_matrix_eq_ofReal, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul] at hab ⊢; push_cast at hab ⊢; linear_combination hab
  obtain ⟨_, _, hz⟩ := (su2Left_combo_eq_zero_iff _ _ _).mp h0
  exact ⟨rx, ry, by simp [hM, show rz = 0 by linarith]⟩

/-- One-dimensional abelian subalgebra $\mathfrak{a} = \mathbb{R} \cdot i(Y \otimes I)$ inside
$\mathfrak{p}$. -/
noncomputable def su2LeftA : LieSubalgebra ℝ su2LeftLieAlg where
  carrier := {M | ∃ ry : ℝ, M.1 = ry • su2LeftY}
  add_mem' := by rintro a b ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
                 exact ⟨r₁ + r₂, by change a.1 + b.1 = _; rw [hr₁, hr₂, add_smul]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by rintro c _ ⟨r, hr⟩; exact ⟨c * r, by change c • _ = _; rw [hr, smul_smul]⟩
  lie_mem' := by
    rintro _ _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩; refine ⟨0, ?_⟩
    change ⁅_, _⁆ = (0 : ℝ) • su2LeftY
    rw [hr₁, hr₂, lie_smul, smul_lie, lie_self, smul_zero, smul_zero, zero_smul]

/-- `su2LeftA` is a maximal abelian subspace inside `su2LeftP`. -/
theorem isMaximalAbelianIn_su2LeftA : IsMaximalAbelianIn su2LeftA su2LeftP := by
  let eY : su2LeftLieAlg := ⟨su2LeftY, (mem_su2LeftLieAlg_iff _).mpr ⟨0, 1, 0, by simp⟩⟩
  have habA : IsLieAbelian su2LeftA := ⟨fun x y ↦ Subtype.ext <| Subtype.ext <| by
    obtain ⟨r₁, hr₁⟩ := x.2; obtain ⟨r₂, hr₂⟩ := y.2
    change ⁅x.1.1, y.1.1⁆ = 0; rw [hr₁, hr₂, lie_smul, smul_lie, lie_self, smul_zero, smul_zero]⟩
  rw [isMaximalAbelianIn_iff]
  refine ⟨habA, fun M ⟨ry, hry⟩ ↦ (mem_su2LeftP_iff M).mpr ⟨0, ry, by simp [hry]⟩,
    fun b hb hbp hab' ↦ ?_⟩
  ext M; refine ⟨fun hM ↦ ?_, fun hM ↦ hab' hM⟩
  obtain ⟨rx, ry, hMxy⟩ := (mem_su2LeftP_iff M).mp (hbp hM)
  have hval : ⁅su2LeftY, M.1⁆ = 0 :=
    congrArg (fun z : b ↦ z.1.1) (hb.trivial (⟨eY, hab' ⟨1, by simp [eY]⟩⟩ : b) ⟨M, hM⟩)
  rw [hMxy, lie_add, lie_smul, lie_smul, lie_self, smul_zero, add_zero,
    lie_su2LeftY_su2LeftX, smul_smul] at hval
  obtain ⟨_, _, hz⟩ := (su2Left_combo_eq_zero_iff 0 0 (rx * 2)).mp (by simpa using hval)
  exact ⟨ry, by simp [hMxy, show rx = 0 by linarith]⟩

private noncomputable def su2LeftQuat (c₀ x₁ x₂ x₃ : ℝ) :
    Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  (c₀ : ℂ) • (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) +
    ((x₁ : ℂ) * Complex.I) • pauliXI + ((x₂ : ℂ) * Complex.I) • pauliYI +
    ((x₃ : ℂ) * Complex.I) • pauliZI

private theorem exp_smul_su2LeftZ (φ : ℝ) :
    NormedSpace.exp (φ • su2LeftZ) = su2LeftQuat (Real.cos φ) 0 0 (Real.sin φ) := by
  rw [su2LeftZ, exp_smul_I_of_sq_eq_one (QuantumInformation.pauliNMat_zero_mul_self _ _) φ]
  ext a b; simp [su2LeftQuat]

private theorem exp_smul_su2LeftY (θ : ℝ) :
    NormedSpace.exp (θ • su2LeftY) = su2LeftQuat (Real.cos θ) 0 (Real.sin θ) 0 := by
  rw [su2LeftY, exp_smul_I_of_sq_eq_one (QuantumInformation.pauliNMat_zero_mul_self _ _) θ]
  ext a b; simp [su2LeftQuat]

private theorem su2LeftQuat_mul (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    su2LeftQuat a₀ a₁ a₂ a₃ * su2LeftQuat b₀ b₁ b₂ b₃ =
      su2LeftQuat (a₀ * b₀ - a₁ * b₁ - a₂ * b₂ - a₃ * b₃)
        (a₀ * b₁ + a₁ * b₀ - a₂ * b₃ + a₃ * b₂)
        (a₀ * b₂ + a₂ * b₀ - a₃ * b₁ + a₁ * b₃)
        (a₀ * b₃ + a₃ * b₀ - a₁ * b₂ + a₂ * b₁) := by
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [su2LeftQuat, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, QuantumInformation.pauliNMat_zero_mul_self,
    pauliXI_mul_pauliYI, pauliYI_mul_pauliXI, pauliYI_mul_pauliZI, pauliZI_mul_pauliYI,
    pauliZI_mul_pauliXI, pauliXI_mul_pauliZI, smul_smul]
  ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, neg_mul, mul_neg]
  push_cast
  linear_combination hI2 *
    ((1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) a b * ((a₁ : ℂ) * b₁ + a₂ * b₂ + a₃ * b₃) +
      Complex.I * pauliXI a b * ((a₂ : ℂ) * b₃ - a₃ * b₂) +
      Complex.I * pauliYI a b * ((a₃ : ℂ) * b₁ - a₁ * b₃) +
      Complex.I * pauliZI a b * ((a₁ : ℂ) * b₂ - a₂ * b₁))

private theorem unit_vec_sq_three {x y z : ℝ} (hr : Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ≠ 0) :
    (x / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 + (y / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 +
      (z / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 = 1 := by
  have hr2 : Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp only [div_pow, ← add_div, hr2]
  exact div_self fun hs ↦ hr (by rw [hs, Real.sqrt_zero])

private theorem exp_su2Left_combo_eq (rx ry rz : ℝ) :
    let r := Real.sqrt (rx ^ 2 + ry ^ 2 + rz ^ 2)
    NormedSpace.exp (rx • su2LeftX + ry • su2LeftY + rz • su2LeftZ) =
      if r = 0 then su2LeftQuat 1 0 0 0
      else su2LeftQuat (Real.cos r) (Real.sin r * (rx / r))
        (Real.sin r * (ry / r)) (Real.sin r * (rz / r)) := by
  dsimp only; set r : ℝ := Real.sqrt (rx ^ 2 + ry ^ 2 + rz ^ 2)
  split_ifs with hr
  · have hs0 : rx ^ 2 + ry ^ 2 + rz ^ 2 = 0 := by
      have := congrArg (· ^ 2) hr; rw [Real.sq_sqrt (by positivity)] at this; linarith
    have hrx : rx = 0 := by nlinarith [sq_nonneg rx, sq_nonneg ry, sq_nonneg rz]
    have hry : ry = 0 := by nlinarith [sq_nonneg rx, sq_nonneg ry, sq_nonneg rz]
    have hrz : rz = 0 := by nlinarith [sq_nonneg rx, sq_nonneg ry, sq_nonneg rz]
    simp [hrx, hry, hrz, su2LeftQuat]
  · let ux := rx / r; let uy := ry / r; let uz := rz / r
    have hu_sq : ux ^ 2 + uy ^ 2 + uz ^ 2 = 1 := unit_vec_sq_three hr
    let P : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
      (ux : ℂ) • pauliXI + (uy : ℂ) • pauliYI + (uz : ℂ) • pauliZI
    have hP_sq : P * P = 1 := by
      have hIP : Complex.I • P = su2LeftQuat 0 ux uy uz := by
        ext a b; simp [P, su2LeftQuat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hIP_sq : (Complex.I • P) * (Complex.I • P) = -1 := by
        rw [hIP, su2LeftQuat_mul, show (0 : ℝ) * 0 - ux * ux - uy * uy - uz * uz = -1 by
          linarith [hu_sq], show 0 * ux + ux * 0 - uy * uz + uz * uy = 0 by ring,
          show 0 * uy + uy * 0 - uz * ux + ux * uz = 0 by ring,
          show 0 * uz + uz * 0 - ux * uy + uy * ux = 0 by ring]
        ext a b; simp [su2LeftQuat]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul] at hIP_sq
      exact neg_inj.mp hIP_sq
    have hrew : rx • su2LeftX + ry • su2LeftY + rz • su2LeftZ = r • (Complex.I • P) := by
      have hrx : rx = r * ux := (mul_div_cancel₀ rx hr).symm
      have hry : ry = r * uy := (mul_div_cancel₀ ry hr).symm
      have hrz : rz = r * uz := (mul_div_cancel₀ rz hr).symm
      rw [real_smul_matrix_eq_ofReal r]; ext a b
      simp only [P, su2LeftX, su2LeftY, su2LeftZ, hrx, hry, hrz, real_smul_matrix_eq_ofReal,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [hrew, exp_smul_I_of_sq_eq_one hP_sq r]
    ext a b; dsimp only [P, ux, uy, uz]
    simp only [su2LeftQuat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring

private theorem su2LeftQuat_mem_matExpImage {c₀ x₁ x₂ x₃ : ℝ}
    (hnorm : c₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 1) :
    su2LeftQuat c₀ x₁ x₂ x₃ ∈ matExpImage (su2LeftLieAlg : Set _) := by
  let s : ℝ := x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2
  let γ : ℝ := Real.arccos c₀
  have hcosγ : Real.cos γ = c₀ := Real.cos_arccos
    (by nlinarith [sq_nonneg x₁, sq_nonneg x₂, sq_nonneg x₃])
    (by nlinarith [sq_nonneg x₁, sq_nonneg x₂, sq_nonneg x₃])
  have hsinγ : Real.sin γ = Real.sqrt s := by
    rw [Real.sin_arccos, show 1 - c₀ ^ 2 = s by dsimp [s]; linarith [hnorm]]
  by_cases hs0 : Real.sqrt s = 0
  · have hs_z : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 0 := by
      have := congrArg (· ^ 2) hs0; rw [Real.sq_sqrt (by positivity)] at this; linarith
    have hx1 : x₁ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg x₂, sq_nonneg x₃]
    have hx2 : x₂ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg x₂, sq_nonneg x₃]
    have hx3 : x₃ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg x₂, sq_nonneg x₃]
    rw [mem_matExpImage_iff]
    refine ⟨γ • su2LeftZ, (mem_su2LeftLieAlg_iff _).mpr ⟨0, 0, γ, by simp⟩, ?_⟩
    rw [exp_smul_su2LeftZ, hcosγ, hsinγ, hs0, hx1, hx2, hx3]
  · by_cases hγ0 : γ = 0
    · have hc₀1 : c₀ = 1 := by rw [← hcosγ, hγ0, Real.cos_zero]
      exact absurd (by
        rw [show s = 0 by dsimp [s]; nlinarith [sq_nonneg x₁, sq_nonneg x₂, sq_nonneg x₃, hnorm,
          hc₀1], Real.sqrt_zero]) hs0
    · let k : ℝ := γ / Real.sqrt s
      have hk_pos : 0 < k := div_pos (lt_of_le_of_ne (Real.arccos_nonneg c₀) (Ne.symm hγ0))
        (lt_of_le_of_ne (Real.sqrt_nonneg s) (Ne.symm hs0))
      rw [mem_matExpImage_iff]
      refine ⟨(k * x₁) • su2LeftX + (k * x₂) • su2LeftY + (k * x₃) • su2LeftZ,
        (mem_su2LeftLieAlg_iff _).mpr ⟨k * x₁, k * x₂, k * x₃, rfl⟩, ?_⟩
      rw [exp_su2Left_combo_eq]
      have hr_eq : Real.sqrt ((k * x₁) ^ 2 + (k * x₂) ^ 2 + (k * x₃) ^ 2) = γ := by
        rw [show (k * x₁) ^ 2 + (k * x₂) ^ 2 + (k * x₃) ^ 2 = k ^ 2 * s by dsimp [s]; ring,
          Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk_pos.le]; exact div_mul_cancel₀ γ hs0
      rw [hr_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hγ0), hcosγ, hsinγ]
      have hd (x : ℝ) : Real.sqrt s * (k * x / γ) = x := by dsimp [k]; field_simp [hs0, hγ0]
      rw [hd x₁, hd x₂, hd x₃]

/-- Explicit Z-Y-Z Euler-angle KAK factorization $\exp(\mathfrak{g}) = K A K$ for `su2LeftLieAlg`
($\mathfrak{su}(2) \otimes I$) with $K = \exp(\mathfrak{k})$ and $A = \exp(\mathfrak{a})$. -/
theorem isKAKDecomposition_su2Left : IsKAKDecomposition su2LeftLieAlg su2LeftK su2LeftA := by
  rw [isKAKDecomposition_iff]
  have hZ_mem : su2LeftZ ∈ su2LeftLieAlg := LieSubalgebra.subset_lieSpan (Or.inr rfl)
  have hY_mem : su2LeftY ∈ su2LeftLieAlg := (mem_su2LeftLieAlg_iff _).mpr ⟨0, 1, 0, by simp⟩
  have hK_mem (φ : ℝ) : su2LeftQuat (Real.cos φ) 0 0 (Real.sin φ) ∈
      matExpImage (Subtype.val '' (su2LeftK : Set su2LeftLieAlg)) :=
    (mem_matExpImage_iff _ _).mpr
      ⟨φ • su2LeftZ, ⟨⟨φ • su2LeftZ, su2LeftLieAlg.smul_mem φ hZ_mem⟩,
        (mem_su2LeftK_iff _).mpr ⟨φ, rfl⟩, rfl⟩, exp_smul_su2LeftZ φ⟩
  have hA_mem (θ : ℝ) : su2LeftQuat (Real.cos θ) 0 (Real.sin θ) 0 ∈
      matExpImage (Subtype.val '' (su2LeftA : Set su2LeftLieAlg)) :=
    (mem_matExpImage_iff _ _).mpr
      ⟨θ • su2LeftY, ⟨⟨θ • su2LeftY, su2LeftLieAlg.smul_mem θ hY_mem⟩, ⟨θ, rfl⟩, rfl⟩,
        exp_smul_su2LeftY θ⟩
  refine Set.Subset.antisymm ?_ ?_
  · rintro M hM
    rw [mem_matExpImage_iff] at hM
    rcases hM with ⟨X, hX, rfl⟩
    obtain ⟨rx, ry, rz, rfl⟩ := (mem_su2LeftLieAlg_iff X).mp hX
    have hquat : ∃ c₀ x₁ x₂ x₃ : ℝ, c₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 1 ∧
        NormedSpace.exp (rx • su2LeftX + ry • su2LeftY + rz • su2LeftZ) =
          su2LeftQuat c₀ x₁ x₂ x₃ := by
      rw [exp_su2Left_combo_eq]; set r := Real.sqrt (rx ^ 2 + ry ^ 2 + rz ^ 2)
      split_ifs with hr
      · exact ⟨1, 0, 0, 0, by norm_num, rfl⟩
      · refine ⟨Real.cos r, Real.sin r * (rx / r), Real.sin r * (ry / r), Real.sin r * (rz / r),
          ?_, rfl⟩
        calc _ = Real.cos r ^ 2 + Real.sin r ^ 2 *
                   ((rx / r) ^ 2 + (ry / r) ^ 2 + (rz / r) ^ 2) := by ring
             _ = 1 := by rw [unit_vec_sq_three hr, mul_one, Real.cos_sq_add_sin_sq]
    obtain ⟨c₀, x₁, x₂, x₃, hnorm, hexp⟩ := hquat; rw [hexp]
    let α : ℂ := ⟨c₀, x₃⟩; let β : ℂ := ⟨x₂, x₁⟩
    have hα2 : ‖α‖ ^ 2 = c₀ ^ 2 + x₃ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_mk]; ring
    have hβ2 : ‖β‖ ^ 2 = x₂ ^ 2 + x₁ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_mk]; ring
    have hab1 : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by linarith [hnorm, hα2, hβ2]
    let θ : ℝ := Real.arccos ‖α‖
    have hcosθ : Real.cos θ = ‖α‖ := Real.cos_arccos (by linarith [norm_nonneg α])
      (by nlinarith [norm_nonneg α, sq_nonneg ‖β‖])
    have hsinθ : Real.sin θ = ‖β‖ := by
      rw [Real.sin_arccos, show 1 - ‖α‖ ^ 2 = ‖β‖ ^ 2 by linarith [hab1],
        Real.sqrt_sq (norm_nonneg β)]
    let u := Complex.arg α; let v := Complex.arg β
    let φ := (u + v) / 2; let ψ := (u - v) / 2
    have hpolar (z : ℂ) : ‖z‖ * Real.cos z.arg = z.re ∧ ‖z‖ * Real.sin z.arg = z.im :=
      ⟨by simp, by simp⟩
    refine ⟨su2LeftQuat (Real.cos φ) 0 0 (Real.sin φ) * su2LeftQuat (Real.cos θ) 0 (Real.sin θ) 0,
      ⟨_, hK_mem φ, _, hA_mem θ, rfl⟩, su2LeftQuat (Real.cos ψ) 0 0 (Real.sin ψ), hK_mem ψ, ?_⟩
    dsimp only; rw [su2LeftQuat_mul, su2LeftQuat_mul]
    congr 1
    · calc _ = Real.cos θ * Real.cos (φ + ψ) := by rw [Real.cos_add]; ring
           _ = c₀ := by rw [hcosθ, show φ + ψ = u by dsimp [φ, ψ]; ring]; exact (hpolar α).1
    · calc _ = Real.sin θ * Real.sin (φ - ψ) := by rw [Real.sin_sub]; ring
           _ = x₁ := by rw [hsinθ, show φ - ψ = v by dsimp [φ, ψ]; ring]; exact (hpolar β).2
    · calc _ = Real.sin θ * Real.cos (φ - ψ) := by rw [Real.cos_sub]; ring
           _ = x₂ := by rw [hsinθ, show φ - ψ = v by dsimp [φ, ψ]; ring]; exact (hpolar β).1
    · calc _ = Real.cos θ * Real.sin (φ + ψ) := by rw [Real.sin_add]; ring
           _ = x₃ := by rw [hcosθ, show φ + ψ = u by dsimp [φ, ψ]; ring]; exact (hpolar α).2
  · rintro M ⟨_, ⟨_, hK1, _, hA, rfl⟩, _, hK2, rfl⟩
    rw [mem_matExpImage_iff] at hK1 hA hK2
    rcases hK1 with ⟨_, ⟨M₁, hM₁, rfl⟩, rfl⟩
    rcases hA with ⟨_, ⟨N₀, hN₀, rfl⟩, rfl⟩
    rcases hK2 with ⟨_, ⟨M₂, hM₂, rfl⟩, rfl⟩
    obtain ⟨φ, hφ⟩ := (mem_su2LeftK_iff M₁).mp hM₁
    obtain ⟨θ, hθ⟩ := hN₀
    obtain ⟨ψ, hψ⟩ := (mem_su2LeftK_iff M₂).mp hM₂
    dsimp only
    rw [hφ, hθ, hψ, exp_smul_su2LeftZ, exp_smul_su2LeftY, exp_smul_su2LeftZ,
      su2LeftQuat_mul, su2LeftQuat_mul]
    refine su2LeftQuat_mem_matExpImage ?_
    calc _ = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
               (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
         _ = 1 := by
           rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq]; ring

/-- Lie algebra isomorphism $\mathfrak{su}(2) \otimes I \simeq_{\mathrm{Lie},\mathbb{R}} I \otimes
\mathfrak{su}(2)$ induced by conjugation with `permMatrixUnitary qubitSwap`. -/
noncomputable def su2SwapLieEquiv : su2LeftLieAlg ≃ₗ⁅ℝ⁆ su2RightLieAlg :=
  unitaryLieSpanEquiv (permMatrixUnitary qubitSwap) su2RightGenSet_eq_unitaryConjSet

/-- Witness B: joint non-vacuity and equivariance of non-abelian Lie closure, Cartan decomposition,
maximal abelian subspace, and Euler-angle KAK factorization between distinct two-qubit subalgebras
`su2LeftLieAlg` ($\mathfrak{su}(2) \otimes I$) and `su2RightLieAlg` ($I \otimes \mathfrak{su}(2)$)
intertwined by the non-identity `qubitSwap` permutation matrix. -/
theorem witness_su2_swap_cartan_kak_equivariance :
    qubitSwap ≠ 1 ∧
    su2LeftGenSet ⊆ (LieAlgebra.Unitary.u (Fin 2 → Bool) : Set _) ∧
    su2LeftLieAlg ≠ su2RightLieAlg ∧
    ¬ IsLieAbelian su2LeftLieAlg ∧
    ((su2RightLieAlg : Set (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) =
      unitaryConjSet (permMatrixUnitary qubitSwap)
        (su2LeftLieAlg : Set (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ))) ∧
    IsCartanDecomposition (su2LeftK.map su2SwapLieEquiv.toLieHom)
      (su2LeftP.map su2SwapLieEquiv.toLinearMap)
      (su2SwapLieEquiv.symm.trans (su2LeftCartanInvolution.trans su2SwapLieEquiv)) ∧
    IsMaximalAbelianIn (su2LeftA.map su2SwapLieEquiv.toLieHom)
      (su2LeftP.map su2SwapLieEquiv.toLinearMap) ∧
    IsKAKDecomposition su2RightLieAlg (su2LeftK.map su2SwapLieEquiv.toLieHom)
      (su2LeftA.map su2SwapLieEquiv.toLieHom) := by
  have hgen := cartan_and_kak_equivariance_of_unitaryConj (permMatrixUnitary qubitSwap)
    su2RightGenSet_eq_unitaryConjSet
  have hC := hgen.2.1 su2LeftK su2LeftP su2LeftCartanInvolution isCartanDecomposition_su2Left
  have hK := hgen.2.2 su2LeftK su2LeftA su2LeftP isMaximalAbelianIn_su2LeftA
    isKAKDecomposition_su2Left
  exact ⟨qubitSwap_ne_one, su2LeftGenSet_subset_u, su2LeftLieAlg_ne_su2RightLieAlg,
    not_isLieAbelian_su2LeftLieAlg, hgen.1, hC.1, hK.1, hK.2.2.2.1⟩

end WitnessSU2Swap

/-! ### 4. Witness C: Split Real $\mathfrak{sl}_2(\mathbb{R})$ Diagonal Cartan Subalgebra -/

section WitnessSL2Cartan

/-- Diagonal Cartan subalgebra $\mathfrak{h} = \mathbb{R} \cdot H$ inside
`LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`, spanned by the trace-zero diagonal basis element
`TauCeti.slFinTwoBasis ℝ 2`. -/
noncomputable def sl2DiagCartan :
    LieSubalgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) where
  carrier := {x | ∃ r : ℝ, x = r • TauCeti.slFinTwoBasis ℝ 2}
  add_mem' := by rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩; exact ⟨r₁ + r₂, (add_smul r₁ r₂ _).symm⟩
  zero_mem' := ⟨0, (zero_smul ℝ _).symm⟩
  smul_mem' := by rintro c _ ⟨r, rfl⟩; exact ⟨c * r, smul_smul c r _⟩
  lie_mem' := by
    rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
    exact ⟨0, by rw [lie_smul, smul_lie, lie_self, smul_zero, smul_zero, zero_smul]⟩

private theorem not_isLieAbelian_sl2 :
    ¬ IsLieAbelian (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
  LieAlgebra.SpecialLinear.sl_non_abelian (Fin 2) ℝ (by decide)

/-- The diagonal Cartan subalgebra `sl2DiagCartan` is nontrivial. -/
theorem nontrivial_sl2DiagCartan : Nontrivial sl2DiagCartan := by
  refine ⟨⟨⟨TauCeti.slFinTwoBasis ℝ 2, ⟨1, (one_smul ℝ _).symm⟩⟩, 0, fun h ↦ ?_⟩⟩
  exact (TauCeti.slFinTwoBasis ℝ).ne_zero 2 (congrArg Subtype.val h)

/-- `sl2DiagCartan` is a diagonalizable Cartan subalgebra of $\mathfrak{sl}_2(\mathbb{R})$. -/
theorem isDiagCartanSubalgebra_sl2DiagCartan :
    IsDiagCartanSubalgebra sl2DiagCartan := by
  let b := TauCeti.slFinTwoBasis ℝ
  have hab : IsLieAbelian sl2DiagCartan := ⟨fun x y ↦ Subtype.ext <| by
    obtain ⟨r₁, hr₁⟩ := x.2; obtain ⟨r₂, hr₂⟩ := y.2
    change ⁅x.1, y.1⁆ = 0; rw [hr₁, hr₂, lie_smul, smul_lie, lie_self, smul_zero, smul_zero]⟩
  refine ⟨hab, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hH : ⁅b 2, x⁆ = 0 := hx (b 2) ⟨1, (one_smul ℝ _).symm⟩
    have hrep : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 + b.repr x 2 • b 2 := by
      simpa only [Fin.sum_univ_three, add_assoc] using (b.sum_repr x).symm
    have hbr :
        (2 * b.repr x 0) • b 0 + (-(2 * b.repr x 1)) • b 1 + (0 : ℝ) • b 2 = 0 := by
      calc (2 * b.repr x 0) • b 0 + (-(2 * b.repr x 1)) • b 1 + (0 : ℝ) • b 2
          = ⁅b 2, b.repr x 0 • b 0 + b.repr x 1 • b 1 + b.repr x 2 • b 2⁆ := by
            rw [lie_add, lie_add, lie_smul, lie_smul, lie_smul,
              TauCeti.lie_slFinTwoBasis_two_zero, TauCeti.lie_slFinTwoBasis_two_one,
              lie_self, smul_zero, zero_smul, smul_smul, smul_neg, smul_smul, neg_smul,
              mul_comm (b.repr x 0) 2, mul_comm (b.repr x 1) 2]
        _ = ⁅b 2, x⁆ := by rw [← hrep]
        _ = 0 := hH
    have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent
      ![2 * b.repr x 0, -(2 * b.repr x 1), 0]
    have hsum0 : ∑ i : Fin 3, (![2 * b.repr x 0, -(2 * b.repr x 1), 0] i) • b i = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hbr
    have h0 : 2 * b.repr x 0 = 0 := by simpa using hlin hsum0 0
    have h1 : -(2 * b.repr x 1) = 0 := by simpa using hlin hsum0 1
    have hc0 : b.repr x 0 = 0 := by linarith
    have hc1 : b.repr x 1 = 0 := by linarith
    refine ⟨b.repr x 2, ?_⟩
    calc x = b.repr x 0 • b 0 + b.repr x 1 • b 1 + b.repr x 2 • b 2 := hrep
      _ = b.repr x 2 • b 2 := by rw [hc0, hc1, zero_smul, zero_smul, zero_add, zero_add]
  · obtain ⟨r, rfl⟩ := hy
    refine b.isDiagonalizable_of_apply_eq_smul (d := ![2 * r, -(2 * r), 0]) fun i ↦ ?_
    fin_cases i
    · change ⁅r • b 2, b 0⁆ = (2 * r) • b 0
      rw [smul_lie, TauCeti.lie_slFinTwoBasis_two_zero, smul_smul, mul_comm]
    · change ⁅r • b 2, b 1⁆ = (-(2 * r)) • b 1
      rw [smul_lie, TauCeti.lie_slFinTwoBasis_two_one, smul_neg, smul_smul, neg_smul, mul_comm]
    · change ⁅r • b 2, b 2⁆ = (0 : ℝ) • b 2
      rw [smul_lie, lie_self, smul_zero, zero_smul]

/-- Witness C: `sl2DiagCartan` is a nontrivial diagonalizable Cartan subalgebra of the
non-abelian real Lie algebra $\mathfrak{sl}_2(\mathbb{R})$, satisfies Mathlib's
`LieSubalgebra.IsCartanSubalgebra`, and transports across Lie algebra automorphisms. -/
theorem witness_sl2_cartanSubalgebra :
    ¬ IsLieAbelian (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) ∧
    Nontrivial sl2DiagCartan ∧
    IsDiagCartanSubalgebra sl2DiagCartan ∧
    sl2DiagCartan.IsCartanSubalgebra ∧
    (∀ e : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆
        LieAlgebra.SpecialLinear.sl (Fin 2) ℝ,
      IsDiagCartanSubalgebra (sl2DiagCartan.map e.toLieHom)) :=
  ⟨not_isLieAbelian_sl2, nontrivial_sl2DiagCartan, isDiagCartanSubalgebra_sl2DiagCartan,
    isDiagCartanSubalgebra_sl2DiagCartan.isCartanSubalgebra,
    fun e ↦ isDiagCartanSubalgebra_sl2DiagCartan.map e⟩

end WitnessSL2Cartan

end Papers.arxiv_2609_14209
