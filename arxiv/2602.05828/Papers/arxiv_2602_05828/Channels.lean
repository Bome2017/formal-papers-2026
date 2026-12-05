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

public import Papers.arxiv_2602_05828.Defs
import Mathlib.Data.Matrix.Basis

/-!
# Dual Channel Maps, Werner–Holevo Channels, and 1-Slot Combs (`arXiv:2602.05828`, §2 & §3.2)

This module defines the complex conjugate `N^*`, Hilbert–Schmidt adjoint `N^\dagger`, and
transpose `N^T` of a linear map, establishes their Choi operator formulas (`main.tex:241-250`),
defines the Werner–Holevo channels `W_d^+` and `W_d^-` (`main.tex:297`), and defines 1-slot
supermap link products, quantum combs, virtual combs, and base norm.

## Main definitions

* `Papers.«arxiv-2602.05828».channelConj`, `Papers.«arxiv-2602.05828».channelAdjoint`,
  `Papers.«arxiv-2602.05828».channelTranspose`: dual transformations of quantum channels (§2).
* `Papers.«arxiv-2602.05828».wernerHolevoPlus`, `Papers.«arxiv-2602.05828».wernerHolevoMinus`:
  symmetric and antisymmetric Werner–Holevo channels (§3.2).
* `Papers.«arxiv-2602.05828».linkProduct1`, `Papers.«arxiv-2602.05828».applySupermap1`,
  `Papers.«arxiv-2602.05828».IsQuantumComb1`, `Papers.«arxiv-2602.05828».IsVirtualComb1`,
  `Papers.«arxiv-2602.05828».baseNorm1`: 1-slot supermaps, combs, virtual combs, and base norm.

## Main results

* `Papers.«arxiv-2602.05828».choiMatrix_channelConj_of_hp`,
  `Papers.«arxiv-2602.05828».choiMatrix_channelTranspose`,
  `Papers.«arxiv-2602.05828».choiMatrix_channelAdjoint_of_hp`: Choi formulas for `N^*`, `N^T`,
  and `N^\dagger`.
* `Papers.«arxiv-2602.05828».isCPTP_wernerHolevoPlus`,
  `Papers.«arxiv-2602.05828».isCPTP_wernerHolevoMinus`: CPTP properties of Werner–Holevo channels.
* `Papers.«arxiv-2602.05828».applySupermap1_kronecker`,
  `Papers.«arxiv-2602.05828».isQuantumComb1_kronecker`: pre- and post-processing 1-slot combs.
-/

public section

namespace Papers.arxiv_2602_05828

open scoped Matrix Kronecker MatrixOrder ComplexOrder

section DualMaps

variable {α β : Type*}

/-- Complex conjugate of a linear map `Φ^*(X) = (Φ(X^*))^*` (`main.tex:244`). -/
def channelConj (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun X := matrixConj (Φ (matrixConj X))
  map_add' X Y := by simp
  map_smul' c X := by simp

theorem channelConj_apply (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (X : Matrix α α ℂ) :
    channelConj Φ X = matrixConj (Φ (matrixConj X)) := by rfl

@[simp]
theorem channelConj_channelConj (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    channelConj (channelConj Φ) = Φ := by
  ext X b₁ b₂
  simp [channelConj_apply]

theorem channelConj_krausMap_apply [Fintype α] {ι : Type*} (s : Finset ι) (K : ι → Matrix β α ℂ)
    (X : Matrix α α ℂ) :
    channelConj (krausMap s K) X = ∑ k ∈ s, matrixConj (K k) * X * (K k)ᵀ := by
  rw [channelConj_apply, krausMap_apply, matrixConj_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [matrixConj_mul, matrixConj_mul, matrixConj_matrixConj, matrixConj_conjTranspose]

theorem choiMatrix_channelConj [DecidableEq α] (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    choiMatrix (channelConj Φ) = matrixConj (choiMatrix Φ) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [choiMatrix_apply, channelConj_apply, matrixConj_apply]

theorem choiMatrix_channelConj_of_hp [Finite α] [DecidableEq α]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hHP : IsHermitianPreserving Φ) :
    choiMatrix (channelConj Φ) = (choiMatrix Φ)ᵀ := by
  rw [choiMatrix_channelConj,
    matrixConj_eq_transpose_of_isHermitian
      ((isHermitianPreserving_iff_choiMatrix_isHermitian Φ).mp hHP)]

theorem isCPTP_channelConj [Fintype α] [Fintype β]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ) :
    IsCPTP (channelConj Φ) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_channelConj]
    exact posSemidef_matrixConj hΦ.choiMatrix_posSemidef
  · rw [isTracePreserving_iff]
    intro X
    rw [channelConj_apply, matrixConj_trace, (isTracePreserving_iff Φ).mp hΦ.tp, matrixConj_trace,
      star_star]

/-- Hilbert–Schmidt adjoint `Φ^\dagger` of a linear map `Φ`, satisfying
`Tr[Yᴴ Φ(X)] = Tr[(Φ^\dagger(Y))ᴴ X]` (`main.tex:203, 246`). -/
def channelAdjoint [Fintype β] [DecidableEq α] (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    Matrix β β ℂ →ₗ[ℂ] Matrix α α ℂ :=
  ofChoiMatrix (Matrix.reindex (Equiv.prodComm α β) (Equiv.prodComm α β)
    (matrixConj (choiMatrix Φ)))

theorem channelAdjoint_apply [Fintype β] [DecidableEq α] (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (Y : Matrix β β ℂ) (a₁ a₂ : α) :
    channelAdjoint Φ Y a₁ a₂ =
      ∑ b₁, ∑ b₂, star (choiMatrix Φ (a₁, b₁) (a₂, b₂)) * Y b₁ b₂ := by
  simp [channelAdjoint, ofChoiMatrix_apply, matrixConj_apply]

theorem choiMatrix_channelAdjoint [Fintype β] [DecidableEq α] [DecidableEq β]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    choiMatrix (channelAdjoint Φ) =
      Matrix.reindex (Equiv.prodComm α β) (Equiv.prodComm α β) (matrixConj (choiMatrix Φ)) :=
  choiMatrix_ofChoiMatrix _

theorem choiMatrix_channelAdjoint_of_hp [Finite α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hHP : IsHermitianPreserving Φ) :
    choiMatrix (channelAdjoint Φ) =
      Matrix.reindex (Equiv.prodComm α β) (Equiv.prodComm α β) (choiMatrix Φ)ᵀ := by
  rw [choiMatrix_channelAdjoint,
    matrixConj_eq_transpose_of_isHermitian
      ((isHermitianPreserving_iff_choiMatrix_isHermitian Φ).mp hHP)]

theorem trace_conjTranspose_mul_channel [Fintype α] [Fintype β] [DecidableEq α]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (Y : Matrix β β ℂ) (X : Matrix α α ℂ) :
    (Yᴴ * Φ X).trace = ((channelAdjoint Φ Y)ᴴ * X).trace := by
  conv_lhs => rw [← ofChoiMatrix_choiMatrix Φ]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    ofChoiMatrix_apply, channelAdjoint_apply, star_sum, star_mul', star_star,
    Finset.mul_sum, Finset.sum_mul]
  trans ∑ a₂ : α, ∑ a₁ : α, ∑ b₁ : β, ∑ b₂ : β,
      star (Y b₁ b₂) * choiMatrix Φ (a₁, b₁) (a₂, b₂) * X a₁ a₂
  · rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext b₂
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a₁
      rw [Finset.sum_comm]
      arg 2; ext b₂
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
    ring
  · refine Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦
      Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
    ring

theorem trace_mul_channel_of_hp [Fintype α] [Fintype β] [DecidableEq α]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hHP : IsHermitianPreserving Φ)
    (O : Matrix β β ℂ) (X : Matrix α α ℂ) :
    (O * Φ X).trace = (channelAdjoint Φ O * X).trace := by
  have h := trace_conjTranspose_mul_channel Φ Oᴴ X
  rw [Matrix.conjTranspose_conjTranspose] at h
  rw [h]
  congr 2
  ext a₁ a₂
  simp only [Matrix.conjTranspose_apply, channelAdjoint_apply, star_sum, star_mul', star_star]
  have hJ := (isHermitianPreserving_iff_choiMatrix_isHermitian Φ).mp hHP
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  have hJ' := congrFun (congrFun hJ.eq (a₂, b₂)) (a₁, b₁)
  simp only [Matrix.conjTranspose_apply] at hJ'
  rw [hJ', mul_comm]

theorem channelAdjoint_krausMap_apply [Fintype α] [Fintype β] [DecidableEq α] {ι : Type*}
    (s : Finset ι) (K : ι → Matrix β α ℂ) (Y : Matrix β β ℂ) :
    channelAdjoint (krausMap s K) Y = ∑ k ∈ s, (K k)ᴴ * Y * K k := by
  ext a₁ a₂
  rw [channelAdjoint_apply]
  have hchoi : ∀ b₁ b₂, choiMatrix (krausMap s K) (a₁, b₁) (a₂, b₂) =
      ∑ k ∈ s, K k b₁ a₁ * star (K k b₂ a₂) := fun b₁ b₂ ↦ by
    rw [choiMatrix_apply, krausMap_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ mul_single_mul_conjTranspose (K k) a₁ a₂ b₁ b₂
  simp_rw [hchoi, star_sum, star_mul', star_star, Finset.sum_mul]
  trans ∑ k ∈ s, ∑ b₁ : β, ∑ b₂ : β, star (K k b₁ a₁) * Y b₁ b₂ * K k b₂ a₂
  · rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext b₂
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
    ring
  · simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
    rw [Finset.sum_mul]

theorem isCompletelyPositive_channelAdjoint [Finite α] [DecidableEq α] [Fintype β]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hCP : IsCompletelyPositive Φ) :
    IsCompletelyPositive (channelAdjoint Φ) := by
  classical
  rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_channelAdjoint]
  have hJ := (isCompletelyPositive_iff_choiMatrix_posSemidef Φ).mp hCP
  exact (posSemidef_matrixConj hJ).submatrix (Equiv.prodComm α β).symm

theorem isUnital_channelAdjoint_of_tp [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hTP : IsTracePreserving Φ) :
    IsUnital (channelAdjoint Φ) := by
  rw [isUnital_iff]
  ext a₁ a₂
  simp only [channelAdjoint_apply, Matrix.one_apply]
  have hsum : (∑ b₁ : β, ∑ b₂ : β, star (choiMatrix Φ (a₁, b₁) (a₂, b₂)) *
      if b₁ = b₂ then (1 : ℂ) else 0) =
      star ((choiMatrix Φ).partialTraceRight a₁ a₂) := by
    simp only [Matrix.partialTraceRight_apply, star_sum]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_eq_single b₁]
    · simp
    · intro b₂ _ hb₂; simp [hb₂.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, (isTracePreserving_iff_partialTraceRight_choiMatrix Φ).mp hTP, Matrix.one_apply]
  by_cases h : a₁ = a₂ <;> simp [h]

/-- Channel transpose `Φ^T = (Φ^\dagger)^*` (`main.tex:245`). -/
def channelTranspose [Fintype β] [DecidableEq α] (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    Matrix β β ℂ →ₗ[ℂ] Matrix α α ℂ :=
  channelConj (channelAdjoint Φ)

theorem channelTranspose_apply [Fintype β] [DecidableEq α] (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (Y : Matrix β β ℂ) (a₁ a₂ : α) :
    channelTranspose Φ Y a₁ a₂ = ∑ b₁, ∑ b₂, choiMatrix Φ (a₁, b₁) (a₂, b₂) * Y b₁ b₂ := by
  simp only [channelTranspose, channelConj_apply, matrixConj_apply, channelAdjoint_apply,
    star_sum, star_mul', star_star]

theorem choiMatrix_channelTranspose [Fintype β] [DecidableEq α] [DecidableEq β]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    choiMatrix (channelTranspose Φ) =
      Matrix.reindex (Equiv.prodComm α β) (Equiv.prodComm α β) (choiMatrix Φ) := by
  rw [channelTranspose, choiMatrix_channelConj, choiMatrix_channelAdjoint]
  ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
  simp [matrixConj_apply]

theorem channelTranspose_krausMap_apply [Fintype α] [Fintype β] [DecidableEq α] {ι : Type*}
    (s : Finset ι) (K : ι → Matrix β α ℂ) (Y : Matrix β β ℂ) :
    channelTranspose (krausMap s K) Y = ∑ k ∈ s, (K k)ᵀ * Y * matrixConj (K k) := by
  simp only [channelTranspose, channelConj_apply, channelAdjoint_krausMap_apply, matrixConj_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [matrixConj_mul, matrixConj_mul, matrixConj_conjTranspose, matrixConj_matrixConj]

theorem channelConj_channelTranspose [Fintype β] [DecidableEq α]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    channelConj (channelTranspose Φ) = channelAdjoint Φ := by
  simp [channelTranspose]

theorem channelTranspose_channelConj [Fintype β] [DecidableEq α]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    channelTranspose (channelConj Φ) = channelAdjoint Φ := by
  classical
  apply choiMatrix_injective
  rw [choiMatrix_channelTranspose, choiMatrix_channelConj, choiMatrix_channelAdjoint]

theorem channelTranspose_channelTranspose [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    channelTranspose (channelTranspose Φ) = Φ := by
  apply choiMatrix_injective
  rw [choiMatrix_channelTranspose, choiMatrix_channelTranspose]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp

theorem channelTranspose_channelAdjoint [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    channelTranspose (channelAdjoint Φ) = channelConj Φ := by
  apply choiMatrix_injective
  rw [choiMatrix_channelTranspose, choiMatrix_channelAdjoint, choiMatrix_channelConj]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp

theorem channelAdjoint_channelTranspose [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    channelAdjoint (channelTranspose Φ) = channelConj Φ := by
  apply choiMatrix_injective
  rw [choiMatrix_channelAdjoint, choiMatrix_channelTranspose, choiMatrix_channelConj]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [matrixConj_apply]

theorem isCompletelyPositive_channelTranspose [Finite α] [DecidableEq α] [Fintype β]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ}
    (hCP : IsCompletelyPositive Φ) :
    IsCompletelyPositive (channelTranspose Φ) := by
  classical
  rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_channelTranspose]
  exact ((isCompletelyPositive_iff_choiMatrix_posSemidef Φ).mp hCP).submatrix
    (Equiv.prodComm α β).symm

theorem channelTranspose_eq_partialTraceRight [Fintype α] [Fintype β] [DecidableEq α]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (Y : Matrix β β ℂ) :
    channelTranspose Φ Y =
      (choiMatrix Φ * ((1 : Matrix α α ℂ) ⊗ₖ Yᵀ)).partialTraceRight := by
  ext a₁ a₂
  simp only [channelTranspose_apply, Matrix.partialTraceRight_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [Finset.sum_eq_single a₂]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
    simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem trace_channelTranspose [Fintype α] [Fintype β] [DecidableEq α]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (Y : Matrix β β ℂ) :
    (channelTranspose Φ Y).trace = ((Φ 1)ᵀ * Y).trace := by
  have h1 : (choiMatrix Φ).partialTraceLeft = Φ 1 := by
    ext b₁ b₂
    simp only [Matrix.partialTraceLeft_apply, choiMatrix_apply]
    have hId : (1 : Matrix α α ℂ) = ∑ a : α, Matrix.single a a (1 : ℂ) := by
      ext i j
      simp only [Matrix.one_apply, Matrix.sum_apply, Matrix.single]
      by_cases h : i = j
      · subst h
        symm
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · symm
        simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hx : x = i
        · subst hx; simp [h]
        · simp [hx]
    conv_rhs => rw [hId, map_sum]
    simp [Matrix.sum_apply]
  rw [channelTranspose_eq_partialTraceRight, Matrix.trace_partialTraceRight,
    ← Matrix.trace_partialTraceLeft, Matrix.partialTraceLeft_mul_one_kronecker, h1,
    Matrix.trace_mul_comm, ← Matrix.trace_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose]

theorem channelConj_eq_transpose_comp_transpose
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ}
    (hHP : IsHermitianPreserving Φ) (X : Matrix α α ℂ) :
    channelConj Φ X = (Φ Xᵀ)ᵀ := by
  have hmc : (matrixConj X)ᴴ = Xᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply, matrixConj_apply]
  rw [channelConj_apply, ← Matrix.conjTranspose_conjTranspose (Φ (matrixConj X)),
    matrixConj_conjTranspose, ← hHP.map_conjTranspose (matrixConj X), hmc]

end DualMaps

section WernerHolevo

variable {α : Type*}

/-- Symmetric Werner–Holevo channel `W_d^+(X) = (Tr(X) I + Xᵀ) / (d + 1)` (`main.tex:297`). -/
noncomputable def wernerHolevoPlus (α : Type*) [Fintype α] [DecidableEq α] :
    Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ where
  toFun X := (((Fintype.card α : ℂ) + 1)⁻¹) • (X.trace • (1 : Matrix α α ℂ) + Xᵀ)
  map_add' X Y := by
    simp only [Matrix.trace_add, Matrix.transpose_add, add_smul]
    module
  map_smul' c X := by
    ext i j
    simp only [Matrix.trace_smul, Matrix.transpose_smul, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

/-- Antisymmetric Werner–Holevo channel `W_d^-(X) = (Tr(X) I - Xᵀ) / (d - 1)` (`main.tex:297`). -/
noncomputable def wernerHolevoMinus (α : Type*) [Fintype α] [DecidableEq α] :
    Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ where
  toFun X := (((Fintype.card α : ℂ) - 1)⁻¹) • (X.trace • (1 : Matrix α α ℂ) - Xᵀ)
  map_add' X Y := by
    simp only [Matrix.trace_add, Matrix.transpose_add, add_smul]
    module
  map_smul' c X := by
    ext i j
    simp only [Matrix.trace_smul, Matrix.transpose_smul, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

theorem wernerHolevoPlus_apply [Fintype α] [DecidableEq α] (X : Matrix α α ℂ) :
    wernerHolevoPlus α X =
      (((Fintype.card α : ℂ) + 1)⁻¹) • (X.trace • (1 : Matrix α α ℂ) + Xᵀ) := by rfl

theorem wernerHolevoMinus_apply [Fintype α] [DecidableEq α] (X : Matrix α α ℂ) :
    wernerHolevoMinus α X =
      (((Fintype.card α : ℂ) - 1)⁻¹) • (X.trace • (1 : Matrix α α ℂ) - Xᵀ) := by rfl

private theorem trace_single_one [Fintype α] [DecidableEq α] (a₁ a₂ : α) :
    (Matrix.single a₁ a₂ (1 : ℂ)).trace = if a₁ = a₂ then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.single]
  by_cases h : a₁ = a₂
  · subst h
    rw [Finset.sum_eq_single a₁]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : a₁ = x
    · subst hx; simp [Ne.symm h]
    · simp [hx]

theorem choiMatrix_wernerHolevoPlus [Fintype α] [DecidableEq α] :
    choiMatrix (wernerHolevoPlus α) = (2 / ((Fintype.card α : ℂ) + 1)) • symProj α := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [choiMatrix_apply, wernerHolevoPlus_apply, symProj_eq]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.transpose_apply,
    trace_single_one, swapOp_apply, smul_eq_mul]
  simp only [Matrix.single]
  by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;>
    by_cases h3 : a₁ = b₂ <;> by_cases h4 : b₁ = a₂ <;>
    simp_all [eq_comm] <;> ring

theorem choiMatrix_wernerHolevoMinus [Fintype α] [DecidableEq α] :
    choiMatrix (wernerHolevoMinus α) = (2 / ((Fintype.card α : ℂ) - 1)) • asymProj α := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [choiMatrix_apply, wernerHolevoMinus_apply, asymProj_eq]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply,
    trace_single_one, swapOp_apply, smul_eq_mul]
  simp only [Matrix.single]
  by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;>
    by_cases h3 : a₁ = b₂ <;> by_cases h4 : b₁ = a₂ <;>
    simp_all [eq_comm] <;> ring

theorem isCPTP_wernerHolevoPlus [Fintype α] [DecidableEq α] :
    IsCPTP (wernerHolevoPlus α) := by
  have hd : ((Fintype.card α : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero (Fintype.card α))
  refine ⟨?_, ?_⟩
  · rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_wernerHolevoPlus]
    have hnonneg : (0 : ℂ) ≤ 2 / ((Fintype.card α : ℂ) + 1) := by
      have hr : (0 : ℝ) ≤ 2 / ((Fintype.card α : ℝ) + 1) := by positivity
      have hcast : ((2 / ((Fintype.card α : ℝ) + 1) : ℝ) : ℂ) =
          2 / ((Fintype.card α : ℂ) + 1) := by push_cast; rfl
      rw [← hcast, Complex.nonneg_iff]
      exact ⟨by rw [Complex.ofReal_re]; exact hr, by rw [Complex.ofReal_im]⟩
    exact symProj_posSemidef.smul hnonneg
  · rw [isTracePreserving_iff]
    intro X
    simp only [wernerHolevoPlus_apply, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
      Matrix.trace_transpose, smul_eq_mul]
    have : X.trace * (Fintype.card α : ℂ) + X.trace = ((Fintype.card α : ℂ) + 1) * X.trace := by
      ring
    rw [this, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

theorem isCPTP_wernerHolevoMinus [Fintype α] [DecidableEq α] (hcard : 2 ≤ Fintype.card α) :
    IsCPTP (wernerHolevoMinus α) := by
  have hdR : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hcard
    linarith
  have hd : ((Fintype.card α : ℂ) - 1) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  refine ⟨?_, ?_⟩
  · rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_wernerHolevoMinus]
    have hnonneg : (0 : ℂ) ≤ 2 / ((Fintype.card α : ℂ) - 1) := by
      have hr : (0 : ℝ) ≤ 2 / ((Fintype.card α : ℝ) - 1) := by positivity
      have hcast : ((2 / ((Fintype.card α : ℝ) - 1) : ℝ) : ℂ) =
          2 / ((Fintype.card α : ℂ) - 1) := by push_cast; rfl
      rw [← hcast, Complex.nonneg_iff]
      exact ⟨by rw [Complex.ofReal_re]; exact hr, by rw [Complex.ofReal_im]⟩
    exact asymProj_posSemidef.smul hnonneg
  · rw [isTracePreserving_iff]
    intro X
    simp only [wernerHolevoMinus_apply, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
      Matrix.trace_transpose, smul_eq_mul]
    have : X.trace * (Fintype.card α : ℂ) - X.trace = ((Fintype.card α : ℂ) - 1) * X.trace := by
      ring
    rw [this, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

theorem isUnital_wernerHolevoPlus [Fintype α] [DecidableEq α] :
    IsUnital (wernerHolevoPlus α) := by
  have hd : ((Fintype.card α : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero (Fintype.card α))
  rw [isUnital_iff]
  simp only [wernerHolevoPlus_apply, Matrix.trace_one, Matrix.transpose_one]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, mul_one]
    field_simp [hd]
  · simp [h]

theorem isUnital_wernerHolevoMinus [Fintype α] [DecidableEq α] (hcard : 2 ≤ Fintype.card α) :
    IsUnital (wernerHolevoMinus α) := by
  have hd : ((Fintype.card α : ℂ) - 1) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
    have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hcard
    linarith
  rw [isUnital_iff]
  simp only [wernerHolevoMinus_apply, Matrix.trace_one, Matrix.transpose_one]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, mul_one]
    field_simp [hd]
  · simp [h]

end WernerHolevo

section OneSlotSupermaps

variable {α β : Type*}

/-- Choi-level link product action `Tr_{AB}[C (Nᵀ ⊗ I_{A'B'})]` of a 1-slot supermap Choi operator
`C` on `((A', A), (B, B'))` applied to a channel Choi operator `N` on `(A, B)` (`main.tex:370`). -/
def linkProduct1 [Fintype α] [Fintype β]
    (C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (N : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q ↦
    ∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β,
      C ((p.1, a₁), (b₁, p.2)) ((q.1, a₂), (b₂, q.2)) * N (a₁, b₁) (a₂, b₂)

theorem linkProduct1_apply [Fintype α] [Fintype β]
    (C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (N : Matrix (α × β) (α × β) ℂ) (a'₁ a'₂ : α) (b'₁ b'₂ : β) :
    linkProduct1 C N (a'₁, b'₁) (a'₂, b'₂) =
      ∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β,
        C ((a'₁, a₁), (b₁, b'₁)) ((a'₂, a₂), (b₂, b'₂)) * N (a₁, b₁) (a₂, b₂) := by rfl

theorem linkProduct1_add_left [Fintype α] [Fintype β]
    (C₁ C₂ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (N : Matrix (α × β) (α × β) ℂ) :
    linkProduct1 (C₁ + C₂) N = linkProduct1 C₁ N + linkProduct1 C₂ N := by
  ext ⟨a'₁, b'₁⟩ ⟨a'₂, b'₂⟩
  simp [linkProduct1_apply, add_mul, Finset.sum_add_distrib]

theorem linkProduct1_sub_left [Fintype α] [Fintype β]
    (C₁ C₂ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (N : Matrix (α × β) (α × β) ℂ) :
    linkProduct1 (C₁ - C₂) N = linkProduct1 C₁ N - linkProduct1 C₂ N := by
  ext ⟨a'₁, b'₁⟩ ⟨a'₂, b'₂⟩
  simp [linkProduct1_apply, sub_mul, Finset.sum_sub_distrib]

theorem linkProduct1_smul_left [Fintype α] [Fintype β] (c : ℂ)
    (C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (N : Matrix (α × β) (α × β) ℂ) :
    linkProduct1 (c • C) N = c • linkProduct1 C N := by
  ext ⟨a'₁, b'₁⟩ ⟨a'₂, b'₂⟩
  simp [linkProduct1_apply, Finset.mul_sum, mul_assoc]

theorem linkProduct1_add_right [Fintype α] [Fintype β]
    (C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (N₁ N₂ : Matrix (α × β) (α × β) ℂ) :
    linkProduct1 C (N₁ + N₂) = linkProduct1 C N₁ + linkProduct1 C N₂ := by
  ext ⟨a'₁, b'₁⟩ ⟨a'₂, b'₂⟩
  simp [linkProduct1_apply, mul_add, Finset.sum_add_distrib]

theorem linkProduct1_smul_right [Fintype α] [Fintype β] (c : ℂ)
    (C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (N : Matrix (α × β) (α × β) ℂ) :
    linkProduct1 C (c • N) = c • linkProduct1 C N := by
  ext ⟨a'₁, b'₁⟩ ⟨a'₂, b'₂⟩
  simp only [linkProduct1_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
    Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  ring

/-- Action of a 1-slot supermap with Choi operator `C` on a linear map `Φ : L(A) → L(B)`. -/
def applySupermap1 [Fintype α] [DecidableEq α] [Fintype β]
    (C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ :=
  ofChoiMatrix (linkProduct1 C (choiMatrix Φ))

@[simp]
theorem choiMatrix_applySupermap1 [Fintype α] [DecidableEq α] [Fintype β]
    (C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    choiMatrix (applySupermap1 C Φ) = linkProduct1 C (choiMatrix Φ) :=
  choiMatrix_ofChoiMatrix _

/-- Pre- and post-processing by channels `E₁ : A' → A` and `E₂ : B → B'` has Choi operator
`J(E₁) ⊗ J(E₂)`. -/
theorem applySupermap1_kronecker [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (E₁ : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) (E₂ : Matrix β β ℂ →ₗ[ℂ] Matrix β β ℂ)
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    applySupermap1 (choiMatrix E₁ ⊗ₖ choiMatrix E₂) Φ = E₂.comp (Φ.comp E₁) := by
  apply choiMatrix_injective
  rw [choiMatrix_applySupermap1]
  ext ⟨a'₁, b'₁⟩ ⟨a'₂, b'₂⟩
  rw [linkProduct1_apply, choiMatrix_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  conv_rhs =>
    rw [← ofChoiMatrix_choiMatrix E₂, ← ofChoiMatrix_choiMatrix Φ, ← ofChoiMatrix_choiMatrix E₁]
  simp only [ofChoiMatrix_apply, Matrix.kroneckerMap_apply]
  have hE1 : ∀ a₁ a₂,
      (∑ i : α, ∑ j : α, choiMatrix E₁ (i, a₁) (j, a₂) * Matrix.single a'₁ a'₂ (1 : ℂ) i j) =
        choiMatrix E₁ (a'₁, a₁) (a'₂, a₂) := fun a₁ a₂ ↦ by
    rw [Finset.sum_eq_single a'₁]
    · rw [Finset.sum_eq_single a'₂]
      · simp
      · intro j _ hj; simp [Matrix.single, hj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [Matrix.single, hi.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hE1]
  have hLHS : (∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β,
      choiMatrix E₁ (a'₁, a₁) (a'₂, a₂) * choiMatrix E₂ (b₁, b'₁) (b₂, b'₂) *
        choiMatrix Φ (a₁, b₁) (a₂, b₂)) =
      ∑ b₁ : β, ∑ b₂ : β, ∑ a₁ : α, ∑ a₂ : α,
        choiMatrix E₂ (b₁, b'₁) (b₂, b'₂) *
          (choiMatrix Φ (a₁, b₁) (a₂, b₂) * choiMatrix E₁ (a'₁, a₁) (a'₂, a₂)) := by
    conv_lhs =>
      arg 2; ext a₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    conv_lhs =>
      arg 2; ext a₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦
      Finset.sum_congr rfl fun a₂ _ ↦ ?_
    ring
  rw [hLHS]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [Finset.mul_sum]

/-- Partial trace over final output `B'` of a 1-slot comb on `((A', A), (B, B'))`. -/
def partialTraceB' [Fintype β]
    (C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) :
    Matrix ((α × α) × β) ((α × α) × β) ℂ :=
  Matrix.of fun p q ↦ ∑ b' : β, C (p.1, (p.2, b')) (q.1, (q.2, b'))

/-- Partial trace over `A` and `B'` of a 1-slot comb on `((A', A), (B, B'))`. -/
def partialTraceAB' [Fintype α] [Fintype β]
    (C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q ↦ ∑ a : α, ∑ b' : β, C ((p.1, a), (p.2, b')) ((q.1, a), (q.2, b'))

theorem partialTraceB'_apply [Fintype β]
    (C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (p q : (α × α) × β) :
    partialTraceB' C p q = ∑ b' : β, C (p.1, (p.2, b')) (q.1, (q.2, b')) := by rfl

theorem partialTraceAB'_apply [Fintype α] [Fintype β]
    (C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (p q : α × β) :
    partialTraceAB' C p q = ∑ a : α, ∑ b' : β, C ((p.1, a), (p.2, b')) ((q.1, a), (q.2, b')) := by
  rfl

/-- A 1-slot quantum comb (CPTP supermap) on `((A', A), (B, B'))`, characterized by its
Choi–Jamiołkowski constraints (`main.tex:362-364, 596-598`). -/
structure IsQuantumComb1 [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) : Prop where
  /-- Complete positivity of the supermap. -/
  posSemidef : C.PosSemidef
  /-- No-signaling from `B` to `A` (`Tr_{B'} C = Tr_{BB'} C ⊗ I_B / d_B`). -/
  causal : partialTraceB' C =
    C.partialTraceRight ⊗ₖ (((Fintype.card β : ℂ)⁻¹) • (1 : Matrix β β ℂ))
  /-- Trace normalization (`Tr_{AB'} C = I_{A'B}`). -/
  norm : partialTraceAB' C = 1

/-- A 1-slot virtual comb is an affine real combination of 1-slot quantum combs
(`main.tex:301-304`). -/
def IsVirtualComb1 [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) : Prop :=
  ∃ (α₁ α₂ : ℝ) (C₁ C₂ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
    0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₁ - α₂ = 1 ∧ IsQuantumComb1 C₁ ∧ IsQuantumComb1 C₂ ∧
      C = (α₁ : ℂ) • C₁ - (α₂ : ℂ) • C₂

/-- Base norm `‖C‖_blacklozenge` of a 1-slot virtual comb (`main.tex:307`). -/
noncomputable def baseNorm1 [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) : ℝ :=
  sInf { r : ℝ | ∃ (α₁ α₂ : ℝ) (C₁ C₂ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
    0 ≤ α₁ ∧ 0 ≤ α₂ ∧ IsQuantumComb1 C₁ ∧ IsQuantumComb1 C₂ ∧
      C = (α₁ : ℂ) • C₁ - (α₂ : ℂ) • C₂ ∧ r = α₁ + α₂ }

theorem isQuantumComb1_kronecker [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Nonempty β]
    {E₁ : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ} {E₂ : Matrix β β ℂ →ₗ[ℂ] Matrix β β ℂ}
    (hE₁ : IsCPTP E₁) (hE₂ : IsCPTP E₂) :
    IsQuantumComb1 (choiMatrix E₁ ⊗ₖ choiMatrix E₂) := by
  have hdB : (Fintype.card β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htr₂ : (choiMatrix E₂).trace = (Fintype.card β : ℂ) := by
    rw [← Matrix.trace_partialTraceRight, hE₂.partialTraceRight_choiMatrix, Matrix.trace_one]
  refine ⟨hE₁.choiMatrix_posSemidef.kronecker hE₂.choiMatrix_posSemidef, ?_, ?_⟩
  · ext ⟨⟨a'₁, a₁⟩, b₁⟩ ⟨⟨a'₂, a₂⟩, b₂⟩
    simp only [partialTraceB'_apply, Matrix.kroneckerMap_apply,
      Matrix.partialTraceRight_kronecker, htr₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    have hpt₂ := congrFun (congrFun hE₂.partialTraceRight_choiMatrix b₁) b₂
    simp only [Matrix.partialTraceRight_apply, Matrix.one_apply] at hpt₂
    rw [hpt₂]
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [↓reduceIte, mul_one]
      field_simp [hdB]
    · simp [hb]
  · ext ⟨a'₁, b₁⟩ ⟨a'₂, b₂⟩
    simp only [partialTraceAB'_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    have hfactor : (∑ a : α, ∑ b' : β,
        choiMatrix E₁ (a'₁, a) (a'₂, a) * choiMatrix E₂ (b₁, b') (b₂, b')) =
        (choiMatrix E₁).partialTraceRight a'₁ a'₂ *
          (choiMatrix E₂).partialTraceRight b₁ b₂ := by
      simp only [Matrix.partialTraceRight_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hfactor, hE₁.partialTraceRight_choiMatrix, hE₂.partialTraceRight_choiMatrix]
    simp only [Matrix.one_apply]
    by_cases ha : a'₁ = a'₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]

theorem IsQuantumComb1.trace_eq [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ} (hC : IsQuantumComb1 C) :
    C.trace = (Fintype.card α : ℂ) * (Fintype.card β : ℂ) := by
  have htr : C.trace = (partialTraceAB' C).trace := by
    simp only [Matrix.trace, Matrix.diag, partialTraceAB'_apply, Fintype.sum_prod_type]
    conv_rhs =>
      arg 2; ext a'
      rw [Finset.sum_comm]
  rw [htr, hC.norm, Matrix.trace_one, Fintype.card_prod, Nat.cast_mul]

theorem applySupermap1_add_left [Fintype α] [DecidableEq α] [Fintype β]
    (C₁ C₂ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    applySupermap1 (C₁ + C₂) Φ = applySupermap1 C₁ Φ + applySupermap1 C₂ Φ := by
  simp only [applySupermap1, linkProduct1_add_left, ofChoiMatrix_add]

theorem applySupermap1_sub_left [Fintype α] [DecidableEq α] [Fintype β]
    (C₁ C₂ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    applySupermap1 (C₁ - C₂) Φ = applySupermap1 C₁ Φ - applySupermap1 C₂ Φ := by
  simp only [applySupermap1, linkProduct1_sub_left, ofChoiMatrix_sub]

theorem applySupermap1_smul_left [Fintype α] [DecidableEq α] [Fintype β] (c : ℂ)
    (C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    applySupermap1 (c • C) Φ = c • applySupermap1 C Φ := by
  simp only [applySupermap1, linkProduct1_smul_left, ofChoiMatrix_smul]

theorem isVirtualComb1_iff [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) :
    IsVirtualComb1 C ↔
      ∃ (α₁ α₂ : ℝ) (C₁ C₂ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
        0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₁ - α₂ = 1 ∧ IsQuantumComb1 C₁ ∧ IsQuantumComb1 C₂ ∧
          C = (α₁ : ℂ) • C₁ - (α₂ : ℂ) • C₂ := Iff.rfl

theorem baseNorm1_le [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {C C₁ C₂ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hC₁ : IsQuantumComb1 C₁) (hC₂ : IsQuantumComb1 C₂)
    (hEq : C = (α₁ : ℂ) • C₁ - (α₂ : ℂ) • C₂) :
    baseNorm1 C ≤ α₁ + α₂ := by
  refine csInf_le ⟨0, ?_⟩ ⟨α₁, α₂, C₁, C₂, hα₁, hα₂, hC₁, hC₂, hEq, rfl⟩
  rintro r ⟨a₁, a₂, _, _, ha₁, ha₂, _, _, _, rfl⟩
  linarith

theorem le_baseNorm1 [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ} {b : ℝ}
    (hV : IsVirtualComb1 C)
    (hb : ∀ (α₁ α₂ : ℝ) (C₁ C₂ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
      0 ≤ α₁ → 0 ≤ α₂ → IsQuantumComb1 C₁ → IsQuantumComb1 C₂ →
      C = (α₁ : ℂ) • C₁ - (α₂ : ℂ) • C₂ → b ≤ α₁ + α₂) :
    b ≤ baseNorm1 C := by
  rcases hV with ⟨α₁, α₂, C₁, C₂, hα₁, hα₂, _, hC₁, hC₂, hEq⟩
  refine le_csInf ⟨α₁ + α₂, α₁, α₂, C₁, C₂, hα₁, hα₂, hC₁, hC₂, hEq, rfl⟩ ?_
  rintro r ⟨a₁, a₂, D₁, D₂, ha₁, ha₂, hD₁, hD₂, hDEq, rfl⟩
  exact hb a₁ a₂ D₁ D₂ ha₁ ha₂ hD₁ hD₂ hDEq

theorem baseNorm1_eq_sInf [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) :
    baseNorm1 C = sInf { r : ℝ | ∃ (α₁ α₂ : ℝ)
      (C₁ C₂ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
      0 ≤ α₁ ∧ 0 ≤ α₂ ∧ IsQuantumComb1 C₁ ∧ IsQuantumComb1 C₂ ∧
        C = (α₁ : ℂ) • C₁ - (α₂ : ℂ) • C₂ ∧ r = α₁ + α₂ } := by rfl

end OneSlotSupermaps

end Papers.arxiv_2602_05828
