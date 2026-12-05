module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Ziao Tang, Guocheng Zhen,
   Yinan Li, Ge Bai, Xin Wang, "Simulation of Adjoints and Petz Recovery Maps for Unknown
   Quantum Channels", arXiv:2602.05828v1, https://arxiv.org/abs/2602.05828v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
import Mathlib.Data.Matrix.Basis

/-!
# Core Quantum Channel and Choi–Jamiołkowski Definitions (`arXiv:2602.05828`, §2)

This module defines finite-dimensional matrix conjugation, bipartite operators (`Φ`, `F`,
`P^s`, `P^a`), the Choi–Jamiołkowski isomorphism, and standard quantum channel predicates
(HP, CP, TP, TN, unital, CPTP) together with Choi's theorem and Kraus representation.

## Main definitions

* `Papers.«arxiv-2602.05828».matrixConj`: entrywise complex conjugation `X^*`.
* `Papers.«arxiv-2602.05828».maxEntangledOp`, `Papers.«arxiv-2602.05828».swapOp`,
  `Papers.«arxiv-2602.05828».symProj`, `Papers.«arxiv-2602.05828».asymProj`: unnormalized
  maximally entangled operator, swap operator, and symmetric/antisymmetric projectors.
* `Papers.«arxiv-2602.05828».tensorIdMap`: ancillary tensor extension `I_R ⊗ Φ`.
* `Papers.«arxiv-2602.05828».choiMatrix`, `Papers.«arxiv-2602.05828».ofChoiMatrix`,
  `Papers.«arxiv-2602.05828».choiEquiv`: Choi–Jamiołkowski isomorphism.
* `Papers.«arxiv-2602.05828».IsHermitianPreserving`,
  `Papers.«arxiv-2602.05828».IsCompletelyPositive`,
  `Papers.«arxiv-2602.05828».IsTracePreserving`,
  `Papers.«arxiv-2602.05828».IsTraceNonincreasing`,
  `Papers.«arxiv-2602.05828».IsUnital`,
  `Papers.«arxiv-2602.05828».IsCPTP`,
  `Papers.«arxiv-2602.05828».krausMap`: quantum channel classes and Kraus maps.

## Main results

* `Papers.«arxiv-2602.05828».isCompletelyPositive_iff_choiMatrix_posSemidef`: Choi's theorem.
* `Papers.«arxiv-2602.05828».isHermitianPreserving_iff_choiMatrix_isHermitian`: Hermiticity
  characterization via the Choi operator.
* `Papers.«arxiv-2602.05828».isTracePreserving_iff_partialTraceRight_choiMatrix`: trace
  preservation criterion `Tr_B(J(Φ)) = I_A`.
-/

public section

namespace Papers.arxiv_2602_05828

open scoped Matrix Kronecker MatrixOrder ComplexOrder

/-- Finite sums of positive semidefinite complex matrices are positive semidefinite. -/
theorem posSemidef_sum {α ι : Type*} {s : Finset ι} {f : ι → Matrix α α ℂ}
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section MatrixOps

variable {α β : Type*}

/-- Entrywise complex conjugation of a complex matrix (`X^*` in `main.tex`). -/
def matrixConj (X : Matrix α β ℂ) : Matrix α β ℂ :=
  X.map star

theorem matrixConj_apply (X : Matrix α β ℂ) (i : α) (j : β) :
    matrixConj X i j = star (X i j) := by rfl

@[simp]
theorem matrixConj_matrixConj (X : Matrix α β ℂ) :
    matrixConj (matrixConj X) = X := by
  ext i j
  simp [matrixConj_apply]

@[simp]
theorem matrixConj_zero : matrixConj (0 : Matrix α β ℂ) = 0 := by
  ext i j
  simp [matrixConj_apply]

@[simp]
theorem matrixConj_add (X Y : Matrix α β ℂ) :
    matrixConj (X + Y) = matrixConj X + matrixConj Y := by
  ext i j
  simp [matrixConj_apply]

@[simp]
theorem matrixConj_sub (X Y : Matrix α β ℂ) :
    matrixConj (X - Y) = matrixConj X - matrixConj Y := by
  ext i j
  simp [matrixConj_apply]

@[simp]
theorem matrixConj_neg (X : Matrix α β ℂ) :
    matrixConj (-X) = -matrixConj X := by
  ext i j
  simp [matrixConj_apply]

@[simp]
theorem matrixConj_smul (c : ℂ) (X : Matrix α β ℂ) :
    matrixConj (c • X) = star c • matrixConj X := by
  ext i j
  simp [matrixConj_apply]

@[simp]
theorem matrixConj_one [DecidableEq α] :
    matrixConj (1 : Matrix α α ℂ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [matrixConj_apply, Matrix.one_apply, h]

@[simp]
theorem matrixConj_transpose (X : Matrix α β ℂ) :
    (matrixConj X)ᵀ = Xᴴ := by
  ext i j
  rfl

@[simp]
theorem matrixConj_transpose' (X : Matrix α β ℂ) :
    matrixConj Xᵀ = Xᴴ := by
  ext i j
  rfl

@[simp]
theorem matrixConj_conjTranspose (X : Matrix α β ℂ) :
    matrixConj Xᴴ = Xᵀ := by
  ext i j
  simp [matrixConj_apply]

theorem matrixConj_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix α β ℂ) :
    matrixConj (∑ k ∈ s, f k) = ∑ k ∈ s, matrixConj (f k) := by
  ext i j
  simp [matrixConj_apply, Matrix.sum_apply]

theorem matrixConj_mul [Fintype β] {γ : Type*} (X : Matrix α β ℂ) (Y : Matrix β γ ℂ) :
    matrixConj (X * Y) = matrixConj X * matrixConj Y := by
  ext i k
  simp [matrixConj_apply, Matrix.mul_apply]

theorem matrixConj_eq_transpose_of_isHermitian {X : Matrix α α ℂ} (hX : X.IsHermitian) :
    matrixConj X = Xᵀ := by
  rw [← matrixConj_conjTranspose, hX.eq]

theorem matrixConj_trace [Fintype α] (X : Matrix α α ℂ) :
    (matrixConj X).trace = star X.trace := by
  simp [matrixConj_apply, Matrix.trace]

@[simp]
theorem matrixConj_single [DecidableEq α] [DecidableEq β] (i : α) (j : β) (c : ℂ) :
    matrixConj (Matrix.single i j c) = Matrix.single i j (star c) := by
  ext a b
  by_cases h : i = a ∧ j = b
  · rcases h with ⟨rfl, rfl⟩
    simp [matrixConj_apply]
  · simp [matrixConj_apply, Matrix.single, h]

/-- Transpose preserves positive semidefiniteness of complex matrices. -/
theorem posSemidef_transpose {X : Matrix α α ℂ} (hX : X.PosSemidef) : Xᵀ.PosSemidef := by
  refine ⟨?_, ?_⟩
  · ext i j
    have hH := congrFun (congrFun hX.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using (congrArg star hH).symm
  · intro v
    let w : α →₀ ℂ := v.mapRange (star : ℂ → ℂ) (star_zero ℂ)
    have hw := hX.2 w
    have hsupp : w.support ⊆ v.support := Finsupp.support_mapRange
    have heq : (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * Xᵀ i j * xj) =
        (w.sum fun i xi ↦ w.sum fun j xj ↦ star xi * X i j * xj) := by
      simp only [Finsupp.sum]
      rw [Finset.sum_subset hsupp (by
        intro i _ hi
        have hwi : w i = 0 := Finsupp.notMem_support_iff.mp hi
        simp [hwi])]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_subset hsupp (by
        intro i _ hi
        have hwi : w i = 0 := Finsupp.notMem_support_iff.mp hi
        simp [hwi])]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [w, Finsupp.mapRange_apply, star_star, Matrix.transpose_apply]
      ring
    rw [heq]
    exact hw

/-- Entrywise complex conjugation preserves positive semidefiniteness. -/
theorem posSemidef_matrixConj {X : Matrix α α ℂ} (hX : X.PosSemidef) :
    (matrixConj X).PosSemidef := by
  rw [matrixConj_eq_transpose_of_isHermitian hX.isHermitian]
  exact posSemidef_transpose hX

/-- Unnormalized maximally entangled operator `Φ_{A'A} = ∑_{i,j} |ii⟩⟨jj|` (`main.tex:237`). -/
def maxEntangledOp (α : Type*) [DecidableEq α] : Matrix (α × α) (α × α) ℂ :=
  Matrix.of fun p q ↦ if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0

theorem maxEntangledOp_apply [DecidableEq α] (p q : α × α) :
    maxEntangledOp α p q = if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0 := by rfl

theorem maxEntangledOp_isHermitian [DecidableEq α] :
    (maxEntangledOp α).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, maxEntangledOp_apply]
  by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;> simp [h1, h2]

theorem maxEntangledOp_posSemidef [DecidableEq α] :
    (maxEntangledOp α).PosSemidef := by
  have h : maxEntangledOp α =
      Matrix.vecMulVec (fun p : α × α ↦ if p.1 = p.2 then (1 : ℂ) else 0)
        (star fun p : α × α ↦ if p.1 = p.2 then (1 : ℂ) else 0) := by
    ext p q
    simp only [maxEntangledOp_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;> simp [h1, h2]
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star _

theorem trace_maxEntangledOp [Fintype α] [DecidableEq α] :
    (maxEntangledOp α).trace = (Fintype.card α : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, maxEntangledOp_apply, and_self, Fintype.sum_prod_type]
  simp

/-- The SWAP operator `F_{A'A}` satisfying `F |ij⟩ = |ji⟩` (`main.tex:237`). -/
def swapOp (α : Type*) [DecidableEq α] : Matrix (α × α) (α × α) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

theorem swapOp_apply [DecidableEq α] (p q : α × α) :
    swapOp α p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by rfl

theorem swapOp_isHermitian [DecidableEq α] : (swapOp α).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, swapOp_apply]
  by_cases h1 : p.1 = q.2 <;> by_cases h2 : p.2 = q.1
  · simp [h1, h2]
  · have h2' : q.1 ≠ p.2 := Ne.symm h2
    simp [h1, h2, h2']
  · have h1' : q.2 ≠ p.1 := Ne.symm h1
    simp [h1, h2, h1']
  · have h1' : q.2 ≠ p.1 := Ne.symm h1
    simp [h1, h1']

theorem swapOp_transpose [DecidableEq α] : (swapOp α)ᵀ = swapOp α := by
  ext p q
  simp only [Matrix.transpose_apply, swapOp_apply]
  by_cases h1 : p.1 = q.2 <;> by_cases h2 : p.2 = q.1
  · simp [h1, h2]
  · have h2' : q.1 ≠ p.2 := Ne.symm h2
    simp [h1, h2, h2']
  · have h1' : q.2 ≠ p.1 := Ne.symm h1
    simp [h1, h2, h1']
  · have h1' : q.2 ≠ p.1 := Ne.symm h1
    simp [h1, h1']

theorem swapOp_mul_self [Fintype α] [DecidableEq α] : swapOp α * swapOp α = 1 := by
  ext p q
  simp only [Matrix.mul_apply, swapOp_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.2]
  · rw [Finset.sum_eq_single p.1]
    · by_cases h : p = q
      · subst h; simp
      · have hne : ¬(p.2 = q.2 ∧ p.1 = q.1) := by
          intro ⟨h2, h1⟩
          exact h (Prod.ext h1 h2)
        simp [h, hne]
    · intro b _ hb
      simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [ha.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem partialTraceRight_swapOp [Fintype α] [DecidableEq α] :
    (swapOp α).partialTraceRight = 1 := by
  ext i j
  simp only [Matrix.partialTraceRight_apply, swapOp_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [h]
  · intro k _ hk
    simp [hk.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem partialTraceLeft_swapOp [Fintype α] [DecidableEq α] :
    (swapOp α).partialTraceLeft = 1 := by
  ext i j
  simp only [Matrix.partialTraceLeft_apply, swapOp_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [h]
  · intro k _ hk
    simp [hk.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem trace_swapOp [Fintype α] [DecidableEq α] :
    (swapOp α).trace = (Fintype.card α : ℂ) := by
  rw [← Matrix.trace_partialTraceRight, partialTraceRight_swapOp, Matrix.trace_one]

/-- Orthogonal projector onto the symmetric subspace `P^s = (I + F) / 2` (`main.tex:335`). -/
noncomputable def symProj (α : Type*) [DecidableEq α] : Matrix (α × α) (α × α) ℂ :=
  ((2 : ℂ)⁻¹) • ((1 : Matrix (α × α) (α × α) ℂ) + swapOp α)

/-- Orthogonal projector onto the antisymmetric subspace `P^a = (I - F) / 2` (`main.tex:335`). -/
noncomputable def asymProj (α : Type*) [DecidableEq α] : Matrix (α × α) (α × α) ℂ :=
  ((2 : ℂ)⁻¹) • ((1 : Matrix (α × α) (α × α) ℂ) - swapOp α)

theorem symProj_eq [DecidableEq α] :
    symProj α = ((2 : ℂ)⁻¹) • ((1 : Matrix (α × α) (α × α) ℂ) + swapOp α) := by rfl

theorem asymProj_eq [DecidableEq α] :
    asymProj α = ((2 : ℂ)⁻¹) • ((1 : Matrix (α × α) (α × α) ℂ) - swapOp α) := by rfl

theorem symProj_add_asymProj [DecidableEq α] :
    symProj α + asymProj α = 1 := by
  ext p q
  simp only [symProj, asymProj, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem symProj_sub_asymProj [DecidableEq α] :
    symProj α - asymProj α = swapOp α := by
  ext p q
  simp only [symProj, asymProj, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem symProj_isHermitian [DecidableEq α] : (symProj α).IsHermitian := by
  simp only [symProj, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, swapOp_isHermitian.eq]
  congr 1
  norm_num

theorem asymProj_isHermitian [DecidableEq α] : (asymProj α).IsHermitian := by
  simp only [asymProj, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, swapOp_isHermitian.eq]
  congr 1
  norm_num

theorem symProj_mul_self [Fintype α] [DecidableEq α] : symProj α * symProj α = symProj α := by
  simp only [symProj, Matrix.smul_mul, Matrix.mul_smul,
    add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, swapOp_mul_self]
  ext p q
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem asymProj_mul_self [Fintype α] [DecidableEq α] : asymProj α * asymProj α = asymProj α := by
  simp only [asymProj, Matrix.smul_mul, Matrix.mul_smul,
    sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, swapOp_mul_self]
  ext p q
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem symProj_mul_asymProj [Fintype α] [DecidableEq α] : symProj α * asymProj α = 0 := by
  simp only [symProj, asymProj, Matrix.smul_mul, Matrix.mul_smul,
    add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, swapOp_mul_self]
  ext p q
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul]
  ring

theorem asymProj_mul_symProj [Fintype α] [DecidableEq α] : asymProj α * symProj α = 0 := by
  simp only [symProj, asymProj, Matrix.smul_mul, Matrix.mul_smul,
    sub_mul, mul_add, Matrix.one_mul, Matrix.mul_one, swapOp_mul_self]
  ext p q
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul]
  ring

theorem symProj_posSemidef [Finite α] [DecidableEq α] : (symProj α).PosSemidef := by
  let := Fintype.ofFinite α
  have h : symProj α = (symProj α)ᴴ * symProj α := by
    rw [symProj_isHermitian.eq, symProj_mul_self]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem asymProj_posSemidef [Finite α] [DecidableEq α] : (asymProj α).PosSemidef := by
  let := Fintype.ofFinite α
  have h : asymProj α = (asymProj α)ᴴ * asymProj α := by
    rw [asymProj_isHermitian.eq, asymProj_mul_self]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem partialTraceRight_symProj [Fintype α] [DecidableEq α] :
    (symProj α).partialTraceRight = (((Fintype.card α : ℂ) + 1) / 2) • (1 : Matrix α α ℂ) := by
  simp only [symProj, Matrix.partialTraceRight_smul, Matrix.partialTraceRight_add,
    Matrix.partialTraceRight_one, partialTraceRight_swapOp]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem partialTraceRight_asymProj [Fintype α] [DecidableEq α] :
    (asymProj α).partialTraceRight = (((Fintype.card α : ℂ) - 1) / 2) • (1 : Matrix α α ℂ) := by
  have hsub : ((1 : Matrix (α × α) (α × α) ℂ) - swapOp α).partialTraceRight =
      (1 : Matrix (α × α) (α × α) ℂ).partialTraceRight - (swapOp α).partialTraceRight := by
    ext i j
    simp only [Matrix.partialTraceRight_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
  rw [asymProj, Matrix.partialTraceRight_smul, hsub, Matrix.partialTraceRight_one,
    partialTraceRight_swapOp]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem partialTraceLeft_symProj [Fintype α] [DecidableEq α] :
    (symProj α).partialTraceLeft = (((Fintype.card α : ℂ) + 1) / 2) • (1 : Matrix α α ℂ) := by
  simp only [symProj, Matrix.partialTraceLeft_smul, Matrix.partialTraceLeft_add,
    Matrix.partialTraceLeft_one, partialTraceLeft_swapOp]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem partialTraceLeft_asymProj [Fintype α] [DecidableEq α] :
    (asymProj α).partialTraceLeft = (((Fintype.card α : ℂ) - 1) / 2) • (1 : Matrix α α ℂ) := by
  have hsub : ((1 : Matrix (α × α) (α × α) ℂ) - swapOp α).partialTraceLeft =
      (1 : Matrix (α × α) (α × α) ℂ).partialTraceLeft - (swapOp α).partialTraceLeft := by
    ext i j
    simp only [Matrix.partialTraceLeft_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
  rw [asymProj, Matrix.partialTraceLeft_smul, hsub, Matrix.partialTraceLeft_one,
    partialTraceLeft_swapOp]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

end MatrixOps

section ChoiIsomorphism

variable {α β γ : Type*}

/-- Tensor product of the identity superoperator on an ancillary system `γ` with a linear map
`Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ`. -/
def tensorIdMap (γ : Type*) (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    Matrix (γ × α) (γ × α) ℂ →ₗ[ℂ] Matrix (γ × β) (γ × β) ℂ where
  toFun X := Matrix.of fun p q ↦ Φ (Matrix.of fun a₁ a₂ ↦ X (p.1, a₁) (q.1, a₂)) p.2 q.2
  map_add' X Y := by
    ext ⟨r₁, b₁⟩ ⟨r₂, b₂⟩
    change Φ (Matrix.of fun a₁ a₂ ↦ (X + Y) (r₁, a₁) (r₂, a₂)) b₁ b₂ =
      Φ (Matrix.of fun a₁ a₂ ↦ X (r₁, a₁) (r₂, a₂)) b₁ b₂ +
        Φ (Matrix.of fun a₁ a₂ ↦ Y (r₁, a₁) (r₂, a₂)) b₁ b₂
    have hsub :
        (Matrix.of fun a₁ a₂ ↦ (X + Y) (r₁, a₁) (r₂, a₂)) =
          (Matrix.of fun a₁ a₂ ↦ X (r₁, a₁) (r₂, a₂)) +
            (Matrix.of fun a₁ a₂ ↦ Y (r₁, a₁) (r₂, a₂)) := by
      ext a₁ a₂; rfl
    rw [hsub, map_add, Matrix.add_apply]
  map_smul' c X := by
    ext ⟨r₁, b₁⟩ ⟨r₂, b₂⟩
    change Φ (Matrix.of fun a₁ a₂ ↦ (c • X) (r₁, a₁) (r₂, a₂)) b₁ b₂ =
      c * Φ (Matrix.of fun a₁ a₂ ↦ X (r₁, a₁) (r₂, a₂)) b₁ b₂
    have hsub :
        (Matrix.of fun a₁ a₂ ↦ (c • X) (r₁, a₁) (r₂, a₂)) =
          c • (Matrix.of fun a₁ a₂ ↦ X (r₁, a₁) (r₂, a₂)) := by
      ext a₁ a₂; rfl
    rw [hsub, map_smul, Matrix.smul_apply, smul_eq_mul]

theorem tensorIdMap_apply (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (X : Matrix (γ × α) (γ × α) ℂ) (r₁ r₂ : γ) (b₁ b₂ : β) :
    tensorIdMap γ Φ X (r₁, b₁) (r₂, b₂) =
      Φ (Matrix.of fun a₁ a₂ ↦ X (r₁, a₁) (r₂, a₂)) b₁ b₂ := by rfl

@[simp]
theorem tensorIdMap_kronecker (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (A : Matrix γ γ ℂ) (B : Matrix α α ℂ) :
    tensorIdMap γ Φ (A ⊗ₖ B) = A ⊗ₖ Φ B := by
  ext ⟨r₁, b₁⟩ ⟨r₂, b₂⟩
  rw [tensorIdMap_apply, Matrix.kroneckerMap_apply]
  have hsub : (Matrix.of fun a₁ a₂ ↦ (A ⊗ₖ B) (r₁, a₁) (r₂, a₂)) = A r₁ r₂ • B := by
    ext a₁ a₂
    simp [Matrix.kroneckerMap_apply]
  rw [hsub, map_smul, Matrix.smul_apply, smul_eq_mul]

theorem tensorIdMap_id :
    tensorIdMap γ (LinearMap.id : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) = LinearMap.id := by
  ext X ⟨r₁, a₁⟩ ⟨r₂, a₂⟩
  rfl

theorem tensorIdMap_comp {δ : Type*} (Ψ : Matrix β β ℂ →ₗ[ℂ] Matrix δ δ ℂ)
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    tensorIdMap γ (Ψ.comp Φ) = (tensorIdMap γ Ψ).comp (tensorIdMap γ Φ) := by
  ext X ⟨r₁, d₁⟩ ⟨r₂, d₂⟩
  rfl

/-- The Choi–Jamiołkowski operator `J(Φ) = (I_A ⊗ Φ)(Φ_{A'A})` of a linear map `Φ`
(`main.tex:241`). -/
def choiMatrix [DecidableEq α] (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  tensorIdMap α Φ (maxEntangledOp α)

theorem choiMatrix_apply [DecidableEq α] (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (a₁ a₂ : α) (b₁ b₂ : β) :
    choiMatrix Φ (a₁, b₁) (a₂, b₂) = Φ (Matrix.single a₁ a₂ 1) b₁ b₂ := by
  simp only [choiMatrix, tensorIdMap_apply]
  refine congrArg (fun M ↦ Φ M b₁ b₂) ?_
  ext i j
  simp only [Matrix.of_apply, maxEntangledOp_apply, Matrix.single]

theorem choiMatrix_add [DecidableEq α] (Φ Ψ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    choiMatrix (Φ + Ψ) = choiMatrix Φ + choiMatrix Ψ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [choiMatrix_apply]

theorem choiMatrix_sub [DecidableEq α] (Φ Ψ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    choiMatrix (Φ - Ψ) = choiMatrix Φ - choiMatrix Ψ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [choiMatrix_apply]

theorem choiMatrix_smul [DecidableEq α] (c : ℂ) (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    choiMatrix (c • Φ) = c • choiMatrix Φ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [choiMatrix_apply]

theorem choiMatrix_sum [DecidableEq α] {ι : Type*} (s : Finset ι)
    (Φ : ι → Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    choiMatrix (∑ i ∈ s, Φ i) = ∑ i ∈ s, choiMatrix (Φ i) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [choiMatrix_apply, LinearMap.sum_apply, Matrix.sum_apply]

/-- Inverse Choi–Jamiołkowski map sending a bipartite operator `J` on `α × β` to the linear map
`X ↦ Tr_α[J (Xᵀ ⊗ I_β)]`. -/
def ofChoiMatrix [Fintype α] (J : Matrix (α × β) (α × β) ℂ) :
    Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun X := Matrix.of fun b₁ b₂ ↦ ∑ a₁, ∑ a₂, J (a₁, b₁) (a₂, b₂) * X a₁ a₂
  map_add' X Y := by
    ext b₁ b₂
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext b₁ b₂
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
    ring

theorem ofChoiMatrix_apply [Fintype α] (J : Matrix (α × β) (α × β) ℂ)
    (X : Matrix α α ℂ) (b₁ b₂ : β) :
    ofChoiMatrix J X b₁ b₂ = ∑ a₁, ∑ a₂, J (a₁, b₁) (a₂, b₂) * X a₁ a₂ := by rfl

theorem ofChoiMatrix_eq_partialTraceLeft [Fintype α] [Fintype β] [DecidableEq β]
    (J : Matrix (α × β) (α × β) ℂ) (X : Matrix α α ℂ) :
    ofChoiMatrix J X = (J * (Xᵀ ⊗ₖ (1 : Matrix β β ℂ))).partialTraceLeft := by
  ext b₁ b₂
  simp only [ofChoiMatrix_apply, Matrix.partialTraceLeft_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
  rw [Finset.sum_eq_single b₂]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp]
theorem choiMatrix_ofChoiMatrix [Fintype α] [DecidableEq α] (J : Matrix (α × β) (α × β) ℂ) :
    choiMatrix (ofChoiMatrix J) = J := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [choiMatrix_apply, ofChoiMatrix_apply]
  rw [Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single a₂]
    · simp
    · intro j _ hj; simp [Matrix.single, hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Matrix.single, hi.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem matrix_eq_sum_single [Fintype α] [DecidableEq α] (X : Matrix α α ℂ) :
    X = ∑ a₁, ∑ a₂, X a₁ a₂ • Matrix.single a₁ a₂ (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro a₂ _ ha₂; simp [Matrix.single, ha₂]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a₁ _ ha₁
    refine Finset.sum_eq_zero fun a₂ _ ↦ ?_
    simp [Matrix.single, ha₁]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp]
theorem ofChoiMatrix_choiMatrix [Fintype α] [DecidableEq α]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    ofChoiMatrix (choiMatrix Φ) = Φ := by
  ext X b₁ b₂
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [ofChoiMatrix_apply, choiMatrix_apply, map_sum, map_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ mul_comm _ _

theorem choiMatrix_injective [Finite α] [DecidableEq α] :
    Function.Injective (choiMatrix (α := α) (β := β)) := by
  let := Fintype.ofFinite α
  intro Φ Ψ h
  rw [← ofChoiMatrix_choiMatrix Φ, ← ofChoiMatrix_choiMatrix Ψ, h]

theorem ofChoiMatrix_add [Fintype α] (J₁ J₂ : Matrix (α × β) (α × β) ℂ) :
    ofChoiMatrix (J₁ + J₂) = ofChoiMatrix J₁ + ofChoiMatrix J₂ := by
  ext X b₁ b₂
  simp [ofChoiMatrix_apply, add_mul, Finset.sum_add_distrib]

theorem ofChoiMatrix_sub [Fintype α] (J₁ J₂ : Matrix (α × β) (α × β) ℂ) :
    ofChoiMatrix (J₁ - J₂) = ofChoiMatrix J₁ - ofChoiMatrix J₂ := by
  ext X b₁ b₂
  simp [ofChoiMatrix_apply, sub_mul, Finset.sum_sub_distrib]

theorem ofChoiMatrix_smul [Fintype α] (c : ℂ) (J : Matrix (α × β) (α × β) ℂ) :
    ofChoiMatrix (c • J) = c • ofChoiMatrix J := by
  ext X b₁ b₂
  simp [ofChoiMatrix_apply, Finset.mul_sum, mul_assoc]

/-- The Choi–Jamiołkowski linear equivalence between superoperators and bipartite matrices. -/
def choiEquiv [Fintype α] [DecidableEq α] :
    (Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) ≃ₗ[ℂ] Matrix (α × β) (α × β) ℂ where
  toFun := choiMatrix
  map_add' := choiMatrix_add
  map_smul' := choiMatrix_smul
  invFun := ofChoiMatrix
  left_inv := ofChoiMatrix_choiMatrix
  right_inv := choiMatrix_ofChoiMatrix

end ChoiIsomorphism

section ChannelClasses

variable {α β : Type*}

/-- A linear map on matrices is Hermitian-preserving (HP) if it sends Hermitian matrices to
Hermitian matrices (`main.tex:239`). -/
def IsHermitianPreserving (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : Prop :=
  ∀ X : Matrix α α ℂ, X.IsHermitian → (Φ X).IsHermitian

/-- A linear map on matrices is completely positive (CP) if `I_R ⊗ Φ` preserves positive
semidefiniteness for every finite-dimensional ancillary system `R` (`main.tex:239`). -/
def IsCompletelyPositive (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : Prop :=
  ∀ (k : ℕ) (X : Matrix (Fin k × α) (Fin k × α) ℂ),
    X.PosSemidef → (tensorIdMap (Fin k) Φ X).PosSemidef

/-- A linear map on matrices is trace-preserving (TP) if `Tr(Φ(X)) = Tr(X)` for all `X`
(`main.tex:239`). -/
def IsTracePreserving [Fintype α] [Fintype β] (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : Prop :=
  ∀ X : Matrix α α ℂ, (Φ X).trace = X.trace

/-- A linear map on matrices is trace-nonincreasing (TN) if `Tr(Φ(X)) ≤ Tr(X)` for all positive
semidefinite `X` (`main.tex:239`). -/
def IsTraceNonincreasing [Fintype α] [Fintype β] (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : Prop :=
  ∀ X : Matrix α α ℂ, X.PosSemidef → (Φ X).trace ≤ X.trace

/-- A linear map on matrices is unital if `Φ(I) = I`. -/
def IsUnital [DecidableEq α] [DecidableEq β] (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : Prop :=
  Φ 1 = 1

theorem isHermitianPreserving_iff (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    IsHermitianPreserving Φ ↔ ∀ X : Matrix α α ℂ, X.IsHermitian → (Φ X).IsHermitian := by rfl

theorem isCompletelyPositive_iff (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    IsCompletelyPositive Φ ↔
      ∀ (k : ℕ) (X : Matrix (Fin k × α) (Fin k × α) ℂ),
        X.PosSemidef → (tensorIdMap (Fin k) Φ X).PosSemidef := by rfl

theorem isTracePreserving_iff [Fintype α] [Fintype β] (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    IsTracePreserving Φ ↔ ∀ X : Matrix α α ℂ, (Φ X).trace = X.trace := by rfl

theorem isTraceNonincreasing_iff [Fintype α] [Fintype β] (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    IsTraceNonincreasing Φ ↔ ∀ X : Matrix α α ℂ, X.PosSemidef → (Φ X).trace ≤ X.trace := by rfl

theorem isUnital_iff [DecidableEq α] [DecidableEq β] (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    IsUnital Φ ↔ Φ 1 = 1 := by rfl

/-- A quantum channel is a completely positive, trace-preserving (CPTP) linear map
(`main.tex:239-240`). -/
structure IsCPTP [Fintype α] [Fintype β] (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : Prop where
  /-- Complete positivity of the channel. -/
  cp : IsCompletelyPositive Φ
  /-- Trace preservation of the channel. -/
  tp : IsTracePreserving Φ

/-- Any Kraus map `X ↦ ∑ k, K_k X K_kᴴ` is linear. -/
def krausMap [Fintype α] {ι : Type*} (s : Finset ι) (K : ι → Matrix β α ℂ) :
    Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun X := ∑ k ∈ s, K k * X * (K k)ᴴ
  map_add' X Y := by
    change ∑ k ∈ s, K k * (X + Y) * (K k)ᴴ =
      (∑ k ∈ s, K k * X * (K k)ᴴ) + ∑ k ∈ s, K k * Y * (K k)ᴴ
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    change ∑ k ∈ s, K k * (c • X) * (K k)ᴴ = c • ∑ k ∈ s, K k * X * (K k)ᴴ
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]

theorem krausMap_apply [Fintype α] {ι : Type*} (s : Finset ι) (K : ι → Matrix β α ℂ)
    (X : Matrix α α ℂ) :
    krausMap s K X = ∑ k ∈ s, K k * X * (K k)ᴴ := by rfl

theorem mul_single_mul_conjTranspose [Fintype α] [DecidableEq α]
    (K : Matrix β α ℂ) (a₁ a₂ : α) (b₁ b₂ : β) :
    (K * Matrix.single a₁ a₂ (1 : ℂ) * Kᴴ) b₁ b₂ = K b₁ a₁ * star (K b₂ a₂) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply]
  rw [Finset.sum_eq_single a₂]
  · rw [Finset.sum_eq_single a₁]
    · simp
    · intro y _ hy; simp [hy.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    have hzero : (∑ y : α, K b₁ y * if a₁ = y ∧ a₂ = x then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by simp [hx.symm]
    rw [hzero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem tensorIdMap_krausMap [Fintype α] {γ ι : Type*} [Fintype γ] [DecidableEq γ]
    (s : Finset ι) (K : ι → Matrix β α ℂ) (X : Matrix (γ × α) (γ × α) ℂ) :
    tensorIdMap γ (krausMap s K) X =
      ∑ k ∈ s, ((1 : Matrix γ γ ℂ) ⊗ₖ K k) * X * ((1 : Matrix γ γ ℂ) ⊗ₖ K k)ᴴ := by
  ext ⟨r₁, b₁⟩ ⟨r₂, b₂⟩
  simp only [tensorIdMap_apply, krausMap_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single r₂]
  · refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [Finset.sum_eq_single r₁]
    · simp only [↓reduceIte, one_mul]
    · intro r _ hr
      refine Finset.sum_eq_zero fun a₁ _ ↦ ?_
      simp [hr.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    refine Finset.sum_eq_zero fun a₂ _ ↦ ?_
    simp [Ne.symm hr]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem isCompletelyPositive_krausMap [Fintype α] {ι : Type*}
    (s : Finset ι) (K : ι → Matrix β α ℂ) :
    IsCompletelyPositive (krausMap s K) := by
  intro k X hX
  rw [tensorIdMap_krausMap]
  refine posSemidef_sum fun i _ ↦ ?_
  exact hX.mul_mul_conjTranspose_same _

/-- Any linear map with positive semidefinite Choi matrix admits a Kraus representation. -/
theorem exists_kraus_of_choiMatrix_posSemidef [Fintype α] [DecidableEq α] [Fintype β]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hJ : (choiMatrix Φ).PosSemidef) :
    ∃ K : (α × β) → Matrix β α ℂ, Φ = krausMap Finset.univ K := by
  classical
  let R : Matrix (α × β) (α × β) ℂ := CFC.sqrt (choiMatrix Φ)
  have hR_pos : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hR_sq : Rᴴ * R = choiMatrix Φ := by
    rw [hR_pos.isHermitian.eq, CFC.sqrt_mul_sqrt_self _ hJ.nonneg]
  refine ⟨fun r ↦ Matrix.of fun b a ↦ star (R r (a, b)), ?_⟩
  rw [← ofChoiMatrix_choiMatrix Φ]
  ext X b₁ b₂
  simp only [ofChoiMatrix_apply, krausMap_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, star_star]
  have hEntry : ∀ a₁ a₂, choiMatrix Φ (a₁, b₁) (a₂, b₂) =
      ∑ r : α × β, star (R r (a₁, b₁)) * R r (a₂, b₂) := fun a₁ a₂ ↦ by
    rw [← hR_sq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Matrix.conjTranspose_apply]
  simp_rw [hEntry, Finset.sum_mul]
  trans ∑ r : α × β, ∑ a₁ : α, ∑ a₂ : α, star (R r (a₁, b₁)) * X a₁ a₂ * R r (a₂, b₂)
  · rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a₂
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
    ring
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]

/-- **Choi's theorem**: a linear map `Φ` is completely positive if and only if its Choi operator
`choiMatrix Φ` is positive semidefinite. -/
theorem isCompletelyPositive_iff_choiMatrix_posSemidef [Finite α] [DecidableEq α] [Finite β]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    IsCompletelyPositive Φ ↔ (choiMatrix Φ).PosSemidef := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  constructor
  · intro hCP
    let e := Fintype.equivFin α
    let P : Matrix (Fin (Fintype.card α) × α) (Fin (Fintype.card α) × α) ℂ :=
      Matrix.submatrix (maxEntangledOp α) (Prod.map e.symm id) (Prod.map e.symm id)
    have hP : P.PosSemidef := maxEntangledOp_posSemidef.submatrix (Prod.map e.symm id)
    have hCP_P : (tensorIdMap (Fin (Fintype.card α)) Φ P).PosSemidef := hCP _ P hP
    have hsub : choiMatrix Φ =
        Matrix.submatrix (tensorIdMap (Fin (Fintype.card α)) Φ P)
          (Prod.map e id) (Prod.map e id) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [choiMatrix, Matrix.submatrix_apply, Prod.map_apply, id_eq, tensorIdMap_apply, P]
      have hM : (Matrix.of fun i j ↦ maxEntangledOp α (a₁, i) (a₂, j)) =
          Matrix.of fun i j ↦ maxEntangledOp α (e.symm (e a₁), i) (e.symm (e a₂), j) := by
        ext i j; simp
      rw [hM]
    rw [hsub]
    exact hCP_P.submatrix (Prod.map e id)
  · intro hJ
    obtain ⟨K, hK⟩ := exists_kraus_of_choiMatrix_posSemidef hJ
    rw [hK]
    exact isCompletelyPositive_krausMap Finset.univ K

theorem IsCompletelyPositive.map_posSemidef_ancilla [Finite α] [Finite β] {γ : Type*} [Finite γ]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hCP : IsCompletelyPositive Φ)
    {X : Matrix (γ × α) (γ × α) ℂ} (hX : X.PosSemidef) :
    (tensorIdMap γ Φ X).PosSemidef := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let := Fintype.ofFinite γ
  obtain ⟨K, rfl⟩ := exists_kraus_of_choiMatrix_posSemidef
    ((isCompletelyPositive_iff_choiMatrix_posSemidef Φ).mp hCP)
  rw [tensorIdMap_krausMap]
  exact posSemidef_sum fun i _ ↦ hX.mul_mul_conjTranspose_same _

theorem IsCompletelyPositive.map_posSemidef
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ}
    (hCP : IsCompletelyPositive Φ) {X : Matrix α α ℂ} (hX : X.PosSemidef) :
    (Φ X).PosSemidef := by
  have h1 : ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ X).PosSemidef :=
    Matrix.PosSemidef.one.kronecker hX
  have h2 := hCP 1 _ h1
  rw [tensorIdMap_kronecker] at h2
  have hsub : Φ X = Matrix.submatrix ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ Φ X)
      (fun b ↦ (0, b)) (fun b ↦ (0, b)) := by
    ext b₁ b₂
    simp [Matrix.kroneckerMap_apply]
  rw [hsub]
  exact h2.submatrix (fun b ↦ (0, b))

theorem IsCompletelyPositive.isHermitianPreserving [Finite α] [Finite β]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ}
    (hCP : IsCompletelyPositive Φ) : IsHermitianPreserving Φ := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  obtain ⟨K, rfl⟩ := exists_kraus_of_choiMatrix_posSemidef
    ((isCompletelyPositive_iff_choiMatrix_posSemidef Φ).mp hCP)
  intro X hX
  simp only [krausMap_apply, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX.eq, Matrix.mul_assoc]

theorem IsHermitianPreserving.map_conjTranspose {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ}
    (hHP : IsHermitianPreserving Φ) (X : Matrix α α ℂ) : Φ Xᴴ = (Φ X)ᴴ := by
  let H₁ : Matrix α α ℂ := ((2 : ℂ)⁻¹) • (X + Xᴴ)
  let H₂ : Matrix α α ℂ := ((2 * Complex.I)⁻¹) • (X - Xᴴ)
  have hH₁ : H₁.IsHermitian := by
    ext i j
    simp only [H₁, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      star_mul', star_add, star_star]
    norm_num
    ring
  have hH₂ : H₂.IsHermitian := by
    ext i j
    simp only [H₂, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      star_mul', star_sub, star_inv₀, Complex.star_def, Complex.conj_I, starRingEnd_self_apply]
    have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    rw [h2, mul_neg, inv_neg]
    ring
  have hdecomp : X = H₁ + Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring
  have hdecomp' : Xᴴ = H₁ - Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring
  have h1 : Φ X = Φ H₁ + Complex.I • Φ H₂ := by
    rw [hdecomp, map_add, LinearMap.map_smul Φ Complex.I H₂]
  have h2 : Φ Xᴴ = Φ H₁ - Complex.I • Φ H₂ := by
    rw [hdecomp', map_sub, LinearMap.map_smul Φ Complex.I H₂]
  rw [h2, h1, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, (hHP H₁ hH₁).eq,
    (hHP H₂ hH₂).eq, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]

theorem isHermitianPreserving_iff_choiMatrix_isHermitian [Finite α] [DecidableEq α]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    IsHermitianPreserving Φ ↔ (choiMatrix Φ).IsHermitian := by
  let := Fintype.ofFinite α
  constructor
  · intro hHP
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.conjTranspose_apply, choiMatrix_apply]
    have hsingle : (Matrix.single a₂ a₁ (1 : ℂ))ᴴ = Matrix.single a₁ a₂ (1 : ℂ) := by
      ext i j
      by_cases h1 : a₁ = i <;> by_cases h2 : a₂ = j
      · subst h1; subst h2; simp
      · simp [Matrix.conjTranspose_apply, Matrix.single, h1, h2]
      · simp [Matrix.conjTranspose_apply, Matrix.single, h1, h2]
      · simp [Matrix.conjTranspose_apply, Matrix.single, h1, h2]
    have h := congrFun (congrFun (hHP.map_conjTranspose (Matrix.single a₂ a₁ 1)) b₁) b₂
    rw [hsingle] at h
    exact h.symm
  · intro hJ X hX
    rw [← ofChoiMatrix_choiMatrix Φ]
    ext b₁ b₂
    simp only [Matrix.conjTranspose_apply, ofChoiMatrix_apply, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
    have hJ' := congrFun (congrFun hJ.eq (a₁, b₁)) (a₂, b₂)
    have hX' := congrFun (congrFun hX.eq a₁) a₂
    simp only [Matrix.conjTranspose_apply] at hJ' hX'
    rw [hJ', hX', mul_comm]

/-- Trace preservation is equivalent to `Tr_B(J(Φ)) = I_A`. -/
theorem isTracePreserving_iff_partialTraceRight_choiMatrix [Fintype α] [DecidableEq α]
    [Fintype β] (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    IsTracePreserving Φ ↔ (choiMatrix Φ).partialTraceRight = 1 := by
  constructor
  · intro hTP
    ext a₁ a₂
    simp only [Matrix.partialTraceRight_apply, choiMatrix_apply, Matrix.one_apply]
    change (Φ (Matrix.single a₁ a₂ 1)).trace = _
    rw [hTP]
    simp only [Matrix.trace, Matrix.diag, Matrix.single]
    by_cases h : a₁ = a₂
    · subst h
      rw [Finset.sum_eq_single a₁]
      · simp
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases h1 : a₁ = x
      · subst h1; simp [Ne.symm h]
      · simp [h1]
  · intro hpt X
    rw [← ofChoiMatrix_choiMatrix Φ]
    simp only [Matrix.trace, Matrix.diag, ofChoiMatrix_apply]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a₁
      rw [Finset.sum_comm]
    have h1 : ∀ a₁ a₂, ∑ b : β, choiMatrix Φ (a₁, b) (a₂, b) * X a₁ a₂ =
        (if a₁ = a₂ then 1 else 0) * X a₁ a₂ := fun a₁ a₂ ↦ by
      rw [← Finset.sum_mul]
      have hpt_entry := congrFun (congrFun hpt a₁) a₂
      simp only [Matrix.partialTraceRight_apply, Matrix.one_apply] at hpt_entry
      rw [hpt_entry]
    simp_rw [h1]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.sum_eq_single a₁]
    · simp
    · intro a₂ _ ha₂; simp [ha₂.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem IsCPTP.isHermitianPreserving [Fintype α] [Fintype β]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ) : IsHermitianPreserving Φ :=
  hΦ.cp.isHermitianPreserving

theorem IsCPTP.map_isDensityMatrix [Fintype α] [Fintype β]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ)
    {ρ : Matrix α α ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (Φ ρ) :=
  ⟨hΦ.cp.map_posSemidef hρ.posSemidef, by rw [hΦ.tp ρ, hρ.trace_eq_one]⟩

theorem IsCPTP.choiMatrix_posSemidef [Fintype α] [DecidableEq α] [Fintype β]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ) :
    (choiMatrix Φ).PosSemidef :=
  (isCompletelyPositive_iff_choiMatrix_posSemidef Φ).mp hΦ.cp

theorem IsCPTP.partialTraceRight_choiMatrix [Fintype α] [DecidableEq α] [Fintype β]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ) :
    (choiMatrix Φ).partialTraceRight = 1 :=
  (isTracePreserving_iff_partialTraceRight_choiMatrix Φ).mp hΦ.tp

theorem IsCPTP.comp [Fintype α] [Fintype β] {γ : Type*} [Fintype γ]
    {Ψ : Matrix β β ℂ →ₗ[ℂ] Matrix γ γ ℂ} {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ}
    (hΨ : IsCPTP Ψ) (hΦ : IsCPTP Φ) : IsCPTP (Ψ.comp Φ) := by
  refine ⟨?_, ?_⟩
  · intro k X hX
    rw [tensorIdMap_comp]
    exact hΨ.cp k _ (hΦ.cp k X hX)
  · intro X
    rw [LinearMap.comp_apply, hΨ.tp, hΦ.tp]

theorem isCPTP_id [Fintype α] :
    IsCPTP (LinearMap.id : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) := by
  refine ⟨?_, fun _ ↦ rfl⟩
  intro k X hX
  simpa [tensorIdMap_id] using hX

end ChannelClasses

end Papers.arxiv_2602_05828
