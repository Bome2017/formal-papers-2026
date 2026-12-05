module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artus Krohn-Grimberghe, "Exact
   certification of a positive-order Rényi additivity violation for an explicit channel pair",
   arXiv:2608.17376, https://arxiv.org/abs/2608.17376. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Channel, Choi Matrix, Partial Transpose, and Rényi Entropy Definitions

This module defines the general finite-dimensional quantum-information objects and proves the
three structural lemmas of `arXiv:2608.17376` (Sections 1–4):

* Choi-representation channels `choiChannel`, tensor-product Choi matrices `tensorChoi`, and
  partial transpose on the output system `partialTransposeRight`.
* Quantum Rényi entropy `renyiEntropy` and minimum output Rényi entropy `minOutputRenyiEntropy`
  on canonical `Cslib.Quantum.IsDensityMatrix` states and Mathlib matrix real powers `ρ ^ p`.
* **Lemma 2** (`lem:product`, `product_expectation_eq_channel_element`): product expectations of
  a Choi matrix equal output matrix elements on conjugated pure states.
* **Lemma 3** (`lem:decomp`, `product_expectation_ge_of_decomp`): decomposable `P + Q^Γ`
  certificates lower-bound product expectations.
* **Spectral lift** (`eigenvalues_mem_Icc_of_pure_bounds`): uniform pure-state numerical-range
  bounds lift to uniform eigenvalue bounds on all mixed input states.
* **Lemma 5** (`lem:envelope`, `rpow_sum_three_ge_extreme`): concave-tangent envelope inequality
  on 3-element spectra constrained to `[ℓ, u]`.
-/

public section

namespace Papers.arxiv_2608_17376

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

section Vectors

variable {ι κ : Type*}

/-- The tensor product `x ⊗ y` of two finite-dimensional complex Euclidean vectors. -/
noncomputable def vecProd (x : EuclideanSpace ℂ ι) (y : EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ (ι × κ) :=
  WithLp.toLp 2 fun p : ι × κ ↦ x.ofLp p.1 * y.ofLp p.2

/-- Entrywise complex conjugate `x̄` of a vector in `EuclideanSpace ℂ ι`. -/
noncomputable def vecConj (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i : ι ↦ star (x.ofLp i)

/-- Entry formula for `vecProd`. -/
theorem vecProd_apply (x : EuclideanSpace ℂ ι) (y : EuclideanSpace ℂ κ) (a : ι) (b : κ) :
    (vecProd x y).ofLp (a, b) = x.ofLp a * y.ofLp b := by
  rfl

/-- Entry formula for `vecConj`. -/
theorem vecConj_apply (x : EuclideanSpace ℂ ι) (a : ι) :
    (vecConj x).ofLp a = star (x.ofLp a) := by
  rfl

/-- Entrywise conjugation is an involution on `EuclideanSpace ℂ ι`. -/
@[simp] theorem vecConj_vecConj (x : EuclideanSpace ℂ ι) : vecConj (vecConj x) = x := by
  ext a
  simp [vecConj]

/-- Entrywise conjugation preserves Euclidean norm. -/
theorem norm_vecConj [Fintype ι] (x : EuclideanSpace ℂ ι) : ‖vecConj x‖ = ‖x‖ := by
  have hsq : ‖vecConj x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun i _ ↦ ?_
    simp [vecConj]
  nlinarith [norm_nonneg (vecConj x), norm_nonneg x]

/-- The norm of a tensor product `x ⊗ y` is `‖x‖ * ‖y‖`. -/
theorem norm_vecProd [Fintype ι] [Fintype κ]
    (x : EuclideanSpace ℂ ι) (y : EuclideanSpace ℂ κ) :
    ‖vecProd x y‖ = ‖x‖ * ‖y‖ := by
  have hsq : ‖vecProd x y‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [vecProd_apply, norm_mul, mul_pow]
  nlinarith [norm_nonneg (vecProd x y), mul_nonneg (norm_nonneg x) (norm_nonneg y)]

end Vectors

section ChannelsAndChoi

variable {ι κ ι₁ κ₁ ι₂ κ₂ : Type*}

/-- The linear map `X ↦ Tr_A(J (Xᵀ ⊗ I_B))` associated to a Choi matrix `J` on `A ⊗ B`. -/
def choiChannel [Fintype ι] [Fintype κ] [DecidableEq κ]
    (J : Matrix (ι × κ) (ι × κ) ℂ) (X : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  partialTraceLeft (J * (Xᵀ ⊗ₖ (1 : Matrix κ κ ℂ)))

/-- Entrywise expansion of `choiChannel J X`. -/
theorem choiChannel_apply [Fintype ι] [Fintype κ] [DecidableEq κ]
    (J : Matrix (ι × κ) (ι × κ) ℂ) (X : Matrix ι ι ℂ) (b b' : κ) :
    choiChannel J X b b' = ∑ a : ι, ∑ a' : ι, J (a, b) (a', b') * X a a' := by
  rw [choiChannel, partialTraceLeft_apply]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.sum_eq_single b']
  · simp [Matrix.kroneckerMap_apply]
  · intro b'' _ hb''
    simp [Matrix.kroneckerMap_apply, hb'']
  · intro hmem
    exact (hmem (Finset.mem_univ b')).elim

/-- `choiChannel J` is additive in the input matrix. -/
theorem choiChannel_add [Fintype ι] [Fintype κ] [DecidableEq κ]
    (J : Matrix (ι × κ) (ι × κ) ℂ) (X Y : Matrix ι ι ℂ) :
    choiChannel J (X + Y) = choiChannel J X + choiChannel J Y := by
  ext b b'
  simp [choiChannel_apply, mul_add, Finset.sum_add_distrib]

/-- `choiChannel J` is `ℂ`-homogeneous in the input matrix. -/
theorem choiChannel_smul [Fintype ι] [Fintype κ] [DecidableEq κ]
    (J : Matrix (ι × κ) (ι × κ) ℂ) (c : ℂ) (X : Matrix ι ι ℂ) :
    choiChannel J (c • X) = c • choiChannel J X := by
  ext b b'
  simp [choiChannel_apply, Finset.mul_sum, mul_left_comm]

/-- `choiChannel J` preserves finite sums. -/
theorem choiChannel_sum [Fintype ι] [Fintype κ] [DecidableEq κ] {α : Type*}
    (J : Matrix (ι × κ) (ι × κ) ℂ) (s : Finset α) (X : α → Matrix ι ι ℂ) :
    choiChannel J (∑ a ∈ s, X a) = ∑ a ∈ s, choiChannel J (X a) := by
  ext b b'
  simp only [choiChannel_apply, Matrix.sum_apply, Finset.mul_sum]
  calc
    ∑ x : ι, ∑ x' : ι, ∑ i ∈ s, J (x, b) (x', b') * X i x x'
      = ∑ x : ι, ∑ i ∈ s, ∑ x' : ι, J (x, b) (x', b') * X i x x' :=
          sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i ∈ s, ∑ x : ι, ∑ x' : ι, J (x, b) (x', b') * X i x x' := Finset.sum_comm

/-- `choiChannel J` preserves positive semidefiniteness when `J` is positive semidefinite. -/
theorem choiChannel_posSemidef [Fintype ι] [Fintype κ] [DecidableEq κ]
    {J : Matrix (ι × κ) (ι × κ) ℂ} (hJ : J.PosSemidef)
    {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    (choiChannel J X).PosSemidef := by
  classical
  have hXH : X.IsHermitian := hX.isHermitian
  have hXspec :
      X = ∑ k : ι, ((hXH.eigenvalues k : ℝ) : ℂ) • pureState (hXH.eigenvectorBasis k) := by
    ext i j
    rw [hXH.apply_eq_sum_eigenvalues i j]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState_apply]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
      mul_assoc]
    rfl
  rw [hXspec, choiChannel_sum]
  refine Finset.sum_induction (fun k ↦ choiChannel J
      (((hXH.eigenvalues k : ℝ) : ℂ) • pureState (hXH.eigenvectorBasis k)))
    (fun M : Matrix κ κ ℂ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun k _ ↦ ?_
  rw [choiChannel_smul]
  have hev : (0 : ℝ) ≤ hXH.eigenvalues k := hX.eigenvalues_nonneg k
  have hpure : (choiChannel J (pureState (hXH.eigenvectorBasis k))).PosSemidef := by
    let v : ι → ℂ := (hXH.eigenvectorBasis k).ofLp
    let M : Matrix (ι × κ) κ ℂ := Matrix.of fun p b ↦ if p.2 = b then star (v p.1) else 0
    have hEq : choiChannel J (pureState (hXH.eigenvectorBasis k)) = Mᴴ * J * M := by
      ext b b'
      rw [choiChannel_apply, Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, Matrix.of_apply,
        Fintype.sum_prod_type]
      have h1 :
          ∑ a' : ι, ∑ b'' : κ,
              (∑ a : ι, ∑ b₁ : κ,
                star (if b₁ = b then star (v a) else 0) * J (a, b₁) (a', b'')) *
                (if b'' = b' then star (v a') else 0) =
            ∑ a' : ι, (∑ a : ι, v a * J (a, b) (a', b')) * star (v a') := by
        refine sum_congr rfl fun a' _ ↦ ?_
        rw [Finset.sum_eq_single b']
        · simp only [↓reduceIte]
          congr 1
          refine sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single b]
          · simp
          · intro b₁ _ hb₁; simp [hb₁]
          · intro hm; exact (hm (Finset.mem_univ b)).elim
        · intro b'' _ hb''; simp [hb'']
        · intro hm; exact (hm (Finset.mem_univ b')).elim
      rw [h1, Finset.sum_comm]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      refine sum_congr rfl fun a' _ ↦ ?_
      simp only [pureState_apply, v]
      ring
    rw [hEq]
    exact hJ.conjTranspose_mul_mul_same M
  have hsmul : ((hXH.eigenvalues k : ℝ) : ℂ) • choiChannel J (pureState (hXH.eigenvectorBasis k)) =
      (hXH.eigenvalues k) • choiChannel J (pureState (hXH.eigenvectorBasis k)) := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul]
  exact hpure.smul hev

/-- If `Tr_B(J) = I_A`, then `choiChannel J` is trace-preserving. -/
theorem choiChannel_trace [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {J : Matrix (ι × κ) (ι × κ) ℂ} (hTP : partialTraceRight J = 1) (X : Matrix ι ι ℂ) :
    (choiChannel J X).trace = X.trace := by
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, choiChannel_apply]
  calc
    ∑ b : κ, ∑ a : ι, ∑ a' : ι, J (a, b) (a', b) * X a a'
      = ∑ a : ι, ∑ a' : ι, (∑ b : κ, J (a, b) (a', b)) * X a a' := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine sum_congr rfl fun a' _ ↦ ?_
          rw [Finset.sum_mul]
    _ = ∑ a : ι, ∑ a' : ι, (1 : Matrix ι ι ℂ) a a' * X a a' := by
          refine sum_congr rfl fun a _ ↦ sum_congr rfl fun a' _ ↦ ?_
          have hEntry := congrFun (congrFun hTP a) a'
          rw [partialTraceRight_apply] at hEntry
          rw [hEntry]
    _ = ∑ a : ι, X a a := by
          refine sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single a]
          · simp
          · intro a' _ ha'; simp [Ne.symm ha']
          · intro hm; exact (hm (Finset.mem_univ a)).elim

/-- A Choi matrix with `J ⪰ 0` and `Tr_B(J) = I_A` defines a density-matrix-preserving channel. -/
theorem choiChannel_isDensityMatrix [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {J : Matrix (ι × κ) (ι × κ) ℂ} (hJ : J.PosSemidef) (hTP : partialTraceRight J = 1)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (choiChannel J ρ) :=
  ⟨choiChannel_posSemidef hJ hρ.posSemidef, by rw [choiChannel_trace hTP, hρ.trace_eq_one]⟩

/-- The Choi matrix of the tensor-product channel `𝒩₁ ⊗ 𝒩₂`, indexed by
`((ι₁ × ι₂) × (κ₁ × κ₂))`. -/
def tensorChoi (J₁ : Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ) (J₂ : Matrix (ι₂ × κ₂) (ι₂ × κ₂) ℂ) :
    Matrix ((ι₁ × ι₂) × (κ₁ × κ₂)) ((ι₁ × ι₂) × (κ₁ × κ₂)) ℂ :=
  fun p q ↦ J₁ (p.1.1, p.2.1) (q.1.1, q.2.1) * J₂ (p.1.2, p.2.2) (q.1.2, q.2.2)

/-- Entry formula for `tensorChoi`. -/
theorem tensorChoi_apply (J₁ : Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ)
    (J₂ : Matrix (ι₂ × κ₂) (ι₂ × κ₂) ℂ) (p q : (ι₁ × ι₂) × (κ₁ × κ₂)) :
    tensorChoi J₁ J₂ p q =
      J₁ (p.1.1, p.2.1) (q.1.1, q.2.1) * J₂ (p.1.2, p.2.2) (q.1.2, q.2.2) := by
  rfl

/-- `tensorChoi J₁ J₂` is a reindexing of the Kronecker product `J₁ ⊗ₖ J₂`, hence PSD when
`J₁` and `J₂` are PSD. -/
theorem tensorChoi_posSemidef
    {J₁ : Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ} {J₂ : Matrix (ι₂ × κ₂) (ι₂ × κ₂) ℂ}
    (hJ₁ : J₁.PosSemidef) (hJ₂ : J₂.PosSemidef) :
    (tensorChoi J₁ J₂).PosSemidef := by
  let e : (ι₁ × ι₂) × (κ₁ × κ₂) ≃ (ι₁ × κ₁) × (ι₂ × κ₂) :=
    { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
      invFun := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hEq : tensorChoi J₁ J₂ = (J₁ ⊗ₖ J₂).submatrix e e := by
    ext p q
    rfl
  rw [hEq]
  exact (hJ₁.kronecker hJ₂).submatrix e

/-- `tensorChoi` preserves the trace-preserving condition `Tr_B(J) = I_A`. -/
theorem partialTraceRight_tensorChoi [Fintype κ₁] [Fintype κ₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {J₁ : Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ} {J₂ : Matrix (ι₂ × κ₂) (ι₂ × κ₂) ℂ}
    (h₁ : partialTraceRight J₁ = 1) (h₂ : partialTraceRight J₂ = 1) :
    partialTraceRight (tensorChoi J₁ J₂) = 1 := by
  ext ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩
  rw [partialTraceRight_apply, Fintype.sum_prod_type]
  have hfactor :
      ∑ b₁ : κ₁, ∑ b₂ : κ₂, tensorChoi J₁ J₂ ((a₁, a₂), (b₁, b₂)) ((a₁', a₂'), (b₁, b₂)) =
        (∑ b₁ : κ₁, J₁ (a₁, b₁) (a₁', b₁)) * (∑ b₂ : κ₂, J₂ (a₂, b₂) (a₂', b₂)) := by
    rw [Finset.sum_mul_sum]
    rfl
  rw [hfactor]
  have he₁ := congrFun (congrFun h₁ a₁) a₁'
  have he₂ := congrFun (congrFun h₂ a₂) a₂'
  rw [partialTraceRight_apply] at he₁ he₂
  rw [he₁, he₂]
  by_cases ha₁ : a₁ = a₁' <;> by_cases ha₂ : a₂ = a₂' <;> simp [Matrix.one_apply, ha₁, ha₂]

/-- On product inputs `X₁ ⊗ₖ X₂`, `choiChannel (tensorChoi J₁ J₂)` acts as the tensor product
`choiChannel J₁ X₁ ⊗ₖ choiChannel J₂ X₂`. -/
theorem choiChannel_tensorChoi_kronecker
    [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂]
    (J₁ : Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ) (J₂ : Matrix (ι₂ × κ₂) (ι₂ × κ₂) ℂ)
    (X₁ : Matrix ι₁ ι₁ ℂ) (X₂ : Matrix ι₂ ι₂ ℂ) :
    choiChannel (tensorChoi J₁ J₂) (X₁ ⊗ₖ X₂) =
      choiChannel J₁ X₁ ⊗ₖ choiChannel J₂ X₂ := by
  ext ⟨b₁, b₂⟩ ⟨b₁', b₂'⟩
  rw [choiChannel_apply, Matrix.kroneckerMap_apply, choiChannel_apply, choiChannel_apply]
  simp only [Fintype.sum_prod_type, tensorChoi_apply, Matrix.kroneckerMap_apply]
  calc
    ∑ a₁ : ι₁, ∑ a₂ : ι₂, ∑ a₁' : ι₁, ∑ a₂' : ι₂,
        J₁ (a₁, b₁) (a₁', b₁') * J₂ (a₂, b₂) (a₂', b₂') * (X₁ a₁ a₁' * X₂ a₂ a₂')
      = ∑ a₁ : ι₁, ∑ a₁' : ι₁, ∑ a₂ : ι₂, ∑ a₂' : ι₂,
          (J₁ (a₁, b₁) (a₁', b₁') * X₁ a₁ a₁') * (J₂ (a₂, b₂) (a₂', b₂') * X₂ a₂ a₂') := by
          refine sum_congr rfl fun a₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine sum_congr rfl fun a₁' _ ↦ sum_congr rfl fun a₂ _ ↦ sum_congr rfl fun a₂' _ ↦ ?_
          ring
    _ = (∑ a₁ : ι₁, ∑ a₁' : ι₁, J₁ (a₁, b₁) (a₁', b₁') * X₁ a₁ a₁') *
          (∑ a₂ : ι₂, ∑ a₂' : ι₂, J₂ (a₂, b₂) (a₂', b₂') * X₂ a₂ a₂') := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Partial transpose on the second (`B`) tensor factor:
`(Q^Γ)_{(a,b),(a',b')} = Q_{(a,b'),(a',b)}`. -/
def partialTransposeRight (Q : Matrix (ι × κ) (ι × κ) ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  fun p q ↦ Q (p.1, q.2) (q.1, p.2)

/-- Entry formula for `partialTransposeRight`. -/
theorem partialTransposeRight_apply (Q : Matrix (ι × κ) (ι × κ) ℂ) (a a' : ι) (b b' : κ) :
    partialTransposeRight Q (a, b) (a', b') = Q (a, b') (a', b) := by
  rfl

/-- Partial transpose commutes with congruence by `D₁ ⊗ₖ I_B` on the left and `D₂ ⊗ₖ I_B` on the
right. -/
theorem partialTransposeRight_kronecker_one_mul_mul
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (D₁ D₂ : Matrix ι ι ℂ) (Q : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTransposeRight ((D₁ ⊗ₖ (1 : Matrix κ κ ℂ)) * Q * (D₂ ⊗ₖ (1 : Matrix κ κ ℂ))) =
      (D₁ ⊗ₖ (1 : Matrix κ κ ℂ)) * partialTransposeRight Q * (D₂ ⊗ₖ (1 : Matrix κ κ ℂ)) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [partialTransposeRight_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hL :
      ∑ x : ι, ∑ y : κ,
          (∑ u : ι, ∑ v : κ,
            D₁ a u * (if b' = v then (1 : ℂ) else 0) * Q (u, v) (x, y)) *
            (D₂ x a' * (if y = b then (1 : ℂ) else 0)) =
        ∑ x : ι, (∑ u : ι, D₁ a u * Q (u, b') (x, b)) * D₂ x a' := by
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, mul_one]
      congr 1
      refine sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single b']
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro hm; exact (hm (Finset.mem_univ b')).elim
    · intro y _ hy; simp [hy]
    · intro hm; exact (hm (Finset.mem_univ b)).elim
  have hR :
      ∑ x : ι, ∑ y : κ,
          (∑ u : ι, ∑ v : κ,
            D₁ a u * (if b = v then (1 : ℂ) else 0) * partialTransposeRight Q (u, v) (x, y)) *
            (D₂ x a' * (if y = b' then (1 : ℂ) else 0)) =
        ∑ x : ι, (∑ u : ι, D₁ a u * Q (u, b') (x, b)) * D₂ x a' := by
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single b']
    · simp only [↓reduceIte, mul_one]
      congr 1
      refine sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single b]
      · simp [partialTransposeRight_apply]
      · intro v _ hv; simp [Ne.symm hv]
      · intro hm; exact (hm (Finset.mem_univ b)).elim
    · intro y _ hy; simp [hy]
    · intro hm; exact (hm (Finset.mem_univ b')).elim
  rw [hL, hR]

/-- **Lemma 2** (`lem:product`, `main.tex:199-219`): for vectors `x ∈ ℂ^ι` and `y ∈ ℂ^κ`, the
product expectation `⟨x ⊗ y | J | x ⊗ y⟩` equals the output matrix element
`⟨y | 𝒩_J(x̄ x̄*) | y⟩`. -/
theorem product_expectation_eq_channel_element
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (J : Matrix (ι × κ) (ι × κ) ℂ) (x : EuclideanSpace ℂ ι) (y : EuclideanSpace ℂ κ) :
    inner ℂ (vecProd x y) (J.toEuclideanLin (vecProd x y)) =
      inner ℂ y ((choiChannel J (pureState (vecConj x))).toEuclideanLin y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (J *ᵥ (vecProd x y).ofLp) ⬝ᵥ star (vecProd x y).ofLp =
    (choiChannel J (pureState (vecConj x)) *ᵥ y.ofLp) ⬝ᵥ star y.ofLp
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, choiChannel_apply,
    pureState_apply, vecProd_apply, vecConj_apply, Pi.star_apply, star_mul', star_star]
  have hL :
      ∑ a : ι, ∑ b : κ,
          (∑ a' : ι, ∑ b' : κ, J (a, b) (a', b') * (x.ofLp a' * y.ofLp b')) *
            (star (x.ofLp a) * star (y.ofLp b)) =
        ∑ b : κ, ∑ b' : κ, ∑ a : ι, ∑ a' : ι,
          J (a, b) (a', b') * (star (x.ofLp a) * x.ofLp a') * y.ofLp b' * star (y.ofLp b) := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ ↦ ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 :
        ∑ a' : ι, ∑ a : ι, ∑ b' : κ,
            J (a, b) (a', b') * (x.ofLp a' * y.ofLp b') * (star (x.ofLp a) * star (y.ofLp b)) =
          ∑ b' : κ, ∑ a : ι, ∑ a' : ι,
            J (a, b) (a', b') * (star (x.ofLp a) * x.ofLp a') * y.ofLp b' * star (y.ofLp b) := by
      rw [Finset.sum_comm]
      trans ∑ a : ι, ∑ b' : κ, ∑ a' : ι,
          J (a, b) (a', b') * (star (x.ofLp a) * x.ofLp a') * y.ofLp b' * star (y.ofLp b)
      · refine sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun b' _ ↦ sum_congr rfl fun a' _ ↦ ?_
        ring
      · rw [Finset.sum_comm]
    exact h1
  have hR :
      ∑ b : κ,
          (∑ b' : κ,
            (∑ a : ι, ∑ a' : ι, J (a, b) (a', b') * (star (x.ofLp a) * x.ofLp a')) * y.ofLp b') *
            star (y.ofLp b) =
        ∑ b : κ, ∑ b' : κ, ∑ a : ι, ∑ a' : ι,
          J (a, b) (a', b') * (star (x.ofLp a) * x.ofLp a') * y.ofLp b' * star (y.ofLp b) := by
    refine sum_congr rfl fun b _ ↦ ?_
    simp_rw [Finset.sum_mul]
  rw [hL, hR]

/-- Partial transpose preserves product expectations up to conjugating the second vector:
`⟨u ⊗ v | Q^Γ | u ⊗ v⟩ = ⟨u ⊗ v̄ | Q | u ⊗ v̄⟩`. -/
theorem product_expectation_partialTransposeRight
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Q : Matrix (ι × κ) (ι × κ) ℂ) (u : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ κ) :
    inner ℂ (vecProd u v) ((partialTransposeRight Q).toEuclideanLin (vecProd u v)) =
      inner ℂ (vecProd u (vecConj v)) (Q.toEuclideanLin (vecProd u (vecConj v))) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change ((partialTransposeRight Q) *ᵥ (vecProd u v).ofLp) ⬝ᵥ star (vecProd u v).ofLp =
    (Q *ᵥ (vecProd u (vecConj v)).ofLp) ⬝ᵥ star (vecProd u (vecConj v)).ofLp
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, partialTransposeRight_apply,
    vecProd_apply, vecConj_apply, Pi.star_apply, star_mul', star_star]
  refine sum_congr rfl fun a _ ↦ ?_
  simp_rw [Finset.sum_mul]
  calc
    ∑ b : κ, ∑ a' : ι, ∑ b' : κ,
        Q (a, b') (a', b) * (u.ofLp a' * v.ofLp b') * (star (u.ofLp a) * star (v.ofLp b))
      = ∑ b : κ, ∑ b' : κ, ∑ a' : ι,
          Q (a, b') (a', b) * (u.ofLp a' * star (v.ofLp b)) * (star (u.ofLp a) * v.ofLp b') := by
          refine sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
          refine sum_congr rfl fun b' _ ↦ sum_congr rfl fun a' _ ↦ ?_
          ring
    _ = ∑ b' : κ, ∑ b : κ, ∑ a' : ι,
          Q (a, b') (a', b) * (u.ofLp a' * star (v.ofLp b)) * (star (u.ofLp a) * v.ofLp b') :=
          Finset.sum_comm
    _ = ∑ b : κ, ∑ a' : ι, ∑ b' : κ,
          Q (a, b) (a', b') * (u.ofLp a' * star (v.ofLp b')) * (star (u.ofLp a) * v.ofLp b) := by
          refine sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]

/-- A matrix satisfying `M - α • 1 ⪰ 0` has real expectation at least `α` on every unit vector. -/
theorem re_inner_ge_of_posSemidef_sub_smul [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {α : ℝ} (hM : (M - (α : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef)
    {w : EuclideanSpace ℂ ι} (hw : ‖w‖ = 1) :
    α ≤ (inner ℂ w (M.toEuclideanLin w)).re := by
  have hq : (0 : ℂ) ≤ star w.ofLp ⬝ᵥ ((M - (α : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ w.ofLp) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 w.ofLp
  have hre : 0 ≤ (star w.ofLp ⬝ᵥ ((M - (α : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ w.ofLp)).re :=
    (Complex.le_def.mp hq).1
  have hcalc :
      star w.ofLp ⬝ᵥ ((M - (α : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ w.ofLp) =
        inner ℂ w (M.toEuclideanLin w) - (α : ℂ) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.one_mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm (star w.ofLp)]
    have hnorm : star w.ofLp ⬝ᵥ w.ofLp = 1 := by
      have h1 : inner ℂ w w = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hw]
        simp
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      exact h1
    rw [hnorm, smul_eq_mul, mul_one]
    rfl
  rw [hcalc, Complex.sub_re, Complex.ofReal_re] at hre
  linarith

/-- **Lemma 3** (`lem:decomp`, `main.tex:232-251`): if a matrix `H` on `A ⊗ B` admits a
decomposition `H = P + Q^Γ` with `P ⪰ α I` and `Q ⪰ β I` (which automatically forces `H` to be
Hermitian), then every unit product expectation satisfies `Re ⟨u ⊗ v | H | u ⊗ v⟩ ≥ α + β`. -/
theorem product_expectation_ge_of_decomp [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {H P Q : Matrix (ι × κ) (ι × κ) ℂ} {α β : ℝ}
    (hdecomp : H = P + partialTransposeRight Q)
    (hP : (P - (α : ℂ) • (1 : Matrix (ι × κ) (ι × κ) ℂ)).PosSemidef)
    (hQ : (Q - (β : ℂ) • (1 : Matrix (ι × κ) (ι × κ) ℂ)).PosSemidef)
    {u : EuclideanSpace ℂ ι} {v : EuclideanSpace ℂ κ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    α + β ≤ (inner ℂ (vecProd u v) (H.toEuclideanLin (vecProd u v))).re := by
  have huv : ‖vecProd u v‖ = 1 := by rw [norm_vecProd, hu, hv, mul_one]
  have huvc : ‖vecProd u (vecConj v)‖ = 1 := by
    rw [norm_vecProd, norm_vecConj, hu, hv, mul_one]
  have h1 : α ≤ (inner ℂ (vecProd u v) (P.toEuclideanLin (vecProd u v))).re :=
    re_inner_ge_of_posSemidef_sub_smul hP huv
  have h2 : β ≤ (inner ℂ (vecProd u (vecConj v)) (Q.toEuclideanLin (vecProd u (vecConj v)))).re :=
    re_inner_ge_of_posSemidef_sub_smul hQ huvc
  rw [← product_expectation_partialTransposeRight] at h2
  have hadd :
      inner ℂ (vecProd u v) (H.toEuclideanLin (vecProd u v)) =
        inner ℂ (vecProd u v) (P.toEuclideanLin (vecProd u v)) +
        inner ℂ (vecProd u v) ((partialTransposeRight Q).toEuclideanLin (vecProd u v)) := by
    rw [hdecomp, map_add, LinearMap.add_apply, inner_add_right]
  rw [hadd, Complex.add_re]
  linarith

/-- Spectral lift (proof mechanism of Proposition 4, `main.tex:291-301`): if a CPTP Choi channel
satisfies uniform output matrix-element bounds `ℓ ≤ Re ⟨y | 𝒩(φφ*) | y⟩ ≤ u` for all unit vectors
`φ ∈ ℂ^ι` and `y ∈ ℂ^κ`, then for every input density matrix `ρ`, every eigenvalue of `𝒩(ρ)` lies
in `[ℓ, u]`. -/
theorem eigenvalues_mem_Icc_of_pure_bounds [Fintype ι] [Fintype κ] [DecidableEq κ]
    {J : Matrix (ι × κ) (ι × κ) ℂ} (hJ : J.PosSemidef)
    {ℓ u : ℝ}
    (hlow : ∀ (φ : EuclideanSpace ℂ ι) (y : EuclideanSpace ℂ κ),
      ‖φ‖ = 1 → ‖y‖ = 1 →
      ℓ ≤ (inner ℂ y ((choiChannel J (pureState φ)).toEuclideanLin y)).re)
    (hhigh : ∀ (φ : EuclideanSpace ℂ ι) (y : EuclideanSpace ℂ κ),
      ‖φ‖ = 1 → ‖y‖ = 1 →
      (inner ℂ y ((choiChannel J (pureState φ)).toEuclideanLin y)).re ≤ u)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (j : κ) :
    ℓ ≤ (choiChannel_posSemidef hJ hρ.posSemidef).isHermitian.eigenvalues j ∧
      (choiChannel_posSemidef hJ hρ.posSemidef).isHermitian.eigenvalues j ≤ u := by
  classical
  set σ := choiChannel J ρ
  have hσH : σ.IsHermitian := (choiChannel_posSemidef hJ hρ.posSemidef).isHermitian
  set y : EuclideanSpace ℂ κ := hσH.eigenvectorBasis j
  have hy : ‖y‖ = 1 := hσH.eigenvectorBasis.orthonormal.1 j
  have heig : hσH.eigenvalues j = (inner ℂ y (σ.toEuclideanLin y)).re := by
    rw [hσH.eigenvalues_eq j, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hρH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  have hρspec :
      ρ = ∑ k : ι, ((hρH.eigenvalues k : ℝ) : ℂ) • pureState (hρH.eigenvectorBasis k) := by
    ext a a'
    rw [hρH.apply_eq_sum_eigenvalues a a']
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState_apply]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
      mul_assoc]
    rfl
  have hsum_eig : ∑ k : ι, hρH.eigenvalues k = 1 := by
    have htr := hρH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    have hre := congrArg RCLike.re htr.symm
    simpa only [map_sum, RCLike.ofReal_re, RCLike.one_re] using hre
  have hσ_expand :
      (inner ℂ y (σ.toEuclideanLin y)).re =
        ∑ k : ι, hρH.eigenvalues k *
          (inner ℂ y
            ((choiChannel J (pureState (hρH.eigenvectorBasis k))).toEuclideanLin y)).re := by
    have hσeq :
        σ = ∑ k : ι, ((hρH.eigenvalues k : ℝ) : ℂ) •
          choiChannel J (pureState (hρH.eigenvectorBasis k)) := by
      dsimp only [σ]
      conv_lhs => rw [hρspec]
      rw [choiChannel_sum]
      refine sum_congr rfl fun k _ ↦ choiChannel_smul J _ _
    rw [hσeq, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [heig, hσ_expand]
  constructor
  · calc
      ℓ = ∑ k : ι, hρH.eigenvalues k * ℓ := by rw [← Finset.sum_mul, hsum_eig, one_mul]
      _ ≤ ∑ k : ι, hρH.eigenvalues k *
            (inner ℂ y
              ((choiChannel J (pureState (hρH.eigenvectorBasis k))).toEuclideanLin y)).re := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (hlow _ y (hρH.eigenvectorBasis.orthonormal.1 k) hy)
            (hρ.posSemidef.eigenvalues_nonneg k)
  · calc
      ∑ k : ι, hρH.eigenvalues k *
          (inner ℂ y ((choiChannel J (pureState (hρH.eigenvectorBasis k))).toEuclideanLin y)).re
        ≤ ∑ k : ι, hρH.eigenvalues k * u := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (hhigh _ y (hρH.eigenvectorBasis.orthonormal.1 k) hy)
            (hρ.posSemidef.eigenvalues_nonneg k)
      _ = u := by rw [← Finset.sum_mul, hsum_eig, one_mul]

end ChannelsAndChoi

section RenyiAndEnvelope

variable {ι κ : Type*}

/-- Quantum Rényi entropy of order `p` for a density matrix `ρ`:
`S_p(ρ) = ln(Tr(ρ^p)) / (1 - p)` (`main.tex:65-69`). -/
noncomputable def renyiEntropy [Fintype ι] [DecidableEq ι] (p : ℝ) (ρ : Matrix ι ι ℂ) : ℝ :=
  Real.log ((ρ ^ p).trace.re) / (1 - p)

/-- Lower bound on `renyiEntropy p ρ` from a positive lower bound on `Re Tr(ρ^p)`. -/
theorem renyiEntropy_ge_of_trace_rpow_ge [Fintype ι] [DecidableEq ι]
    {p c : ℝ} {ρ : Matrix ι ι ℂ} (hp₁ : p < 1) (hc : 0 < c) (h : c ≤ ((ρ ^ p).trace).re) :
    Real.log c / (1 - p) ≤ renyiEntropy p ρ :=
  div_le_div_of_nonneg_right (Real.log_le_log hc h) (by linarith)

/-- Exact formula for `renyiEntropy p ρ` when `Re Tr(ρ^p) = c`. -/
theorem renyiEntropy_eq_of_trace_rpow_eq [Fintype ι] [DecidableEq ι]
    {p c : ℝ} {ρ : Matrix ι ι ℂ} (h : ((ρ ^ p).trace).re = c) :
    renyiEntropy p ρ = Real.log c / (1 - p) := by
  rw [renyiEntropy, h]

/-- For a positive semidefinite matrix `ρ`, `Re Tr(ρ^p) = ∑ i, λ_i(ρ)^p`. -/
theorem trace_rpow_re_eq_sum_eigenvalues [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (p : ℝ) :
    ((ρ ^ p).trace).re = ∑ i : ι, (hρ.isHermitian.eigenvalues i) ^ p := by
  have h1 :
      (ρ ^ p).trace = ∑ i : ι, (RCLike.ofReal ((hρ.isHermitian.eigenvalues i) ^ p) : ℂ) := by
    rw [CFC.rpow_eq_cfc_real hρ.nonneg, hρ.isHermitian.trace_cfc]
  have h := congrArg RCLike.re h1
  rw [← RCLike.re_to_complex]
  simpa only [map_sum, RCLike.ofReal_re] using h

/-- For a positive semidefinite matrix `ρ`, `renyiEntropy p ρ` equals
`Real.log (∑ i, λ_i(ρ)^p) / (1 - p)`. -/
theorem renyiEntropy_eq_sum_eigenvalues [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (p : ℝ) :
    renyiEntropy p ρ = Real.log (∑ i : ι, (hρ.isHermitian.eigenvalues i) ^ p) / (1 - p) := by
  rw [renyiEntropy, trace_rpow_re_eq_sum_eigenvalues hρ p]

/-- Minimum output Rényi entropy of order `p` for a quantum channel `𝒩` (`main.tex:70-72`):
`S_p^{min}(𝒩) = inf { S_p(𝒩(ρ)) | IsDensityMatrix ρ }`. -/
noncomputable def minOutputRenyiEntropy [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ℝ) (N : Matrix ι ι ℂ → Matrix κ κ ℂ) : ℝ :=
  sInf { r : ℝ | ∃ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ ∧ r = renyiEntropy p (N ρ) }

/-- A uniform lower bound `c ≤ S_p(𝒩(ρ))` over all density matrices `ρ` implies
`c ≤ S_p^{min}(𝒩)` (assuming `Nonempty ι`). -/
theorem minOutputRenyiEntropy_ge_of_forall [Fintype ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] {p c : ℝ} {N : Matrix ι ι ℂ → Matrix κ κ ℂ}
    (h : ∀ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ → c ≤ renyiEntropy p (N ρ)) :
    c ≤ minOutputRenyiEntropy p N := by
  classical
  apply le_csInf
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    let ψ : EuclideanSpace ℂ ι := EuclideanSpace.single i₀ (1 : ℂ)
    have hψ : ‖ψ‖ = 1 := by simp [ψ]
    exact ⟨renyiEntropy p (N (pureState ψ)), pureState ψ, isDensityMatrix_pureState hψ, rfl⟩
  · rintro r ⟨ρ, hρ, rfl⟩
    exact h ρ hρ

/-- Any single input density matrix `ρ` upper-bounds `S_p^{min}(𝒩)` once the output Rényi entropies
are bounded below (e.g. nonnegative for `0 < p < 1`). -/
theorem minOutputRenyiEntropy_le_of_witness [Fintype ι] [Fintype κ] [DecidableEq κ]
    {p c : ℝ} {N : Matrix ι ι ℂ → Matrix κ κ ℂ}
    (hbdd : ∀ σ : Matrix ι ι ℂ, IsDensityMatrix σ → c ≤ renyiEntropy p (N σ))
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    minOutputRenyiEntropy p N ≤ renyiEntropy p (N ρ) := by
  apply csInf_le
  · refine ⟨c, ?_⟩
    rintro r ⟨σ, hσ, rfl⟩
    exact hbdd σ hσ
  · exact ⟨ρ, hρ, rfl⟩

/-- For any density matrix `σ` and `0 < p < 1`, `0 ≤ renyiEntropy p σ` (since every eigenvalue
`λ ∈ [0, 1]` satisfies `λ^p ≥ λ`, so `Tr(σ^p) ≥ Tr(σ) = 1`). -/
theorem renyiEntropy_nonneg [Fintype κ] [DecidableEq κ]
    {σ : Matrix κ κ ℂ} (hσ : IsDensityMatrix σ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    0 ≤ renyiEntropy p σ := by
  rw [renyiEntropy_eq_sum_eigenvalues hσ.posSemidef p]
  have hsum1 : ∑ i : κ, hσ.posSemidef.isHermitian.eigenvalues i = 1 := by
    have htr := hσ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
    rw [hσ.trace_eq_one] at htr
    have hre := congrArg RCLike.re htr.symm
    simpa only [map_sum, RCLike.ofReal_re, RCLike.one_re] using hre
  have hge1 : 1 ≤ ∑ i : κ, (hσ.posSemidef.isHermitian.eigenvalues i) ^ p := by
    rw [← hsum1]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h0 : 0 ≤ hσ.posSemidef.isHermitian.eigenvalues i := hσ.posSemidef.eigenvalues_nonneg i
    have h1 : hσ.posSemidef.isHermitian.eigenvalues i ≤ 1 := by
      rw [← hsum1]
      exact Finset.single_le_sum (fun j _ ↦ hσ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
    rcases eq_or_lt_of_le h0 with hz | hpos
    · rw [← hz, Real.zero_rpow hp₀.ne']
    · calc
        hσ.posSemidef.isHermitian.eigenvalues i
          = (hσ.posSemidef.isHermitian.eigenvalues i) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (hσ.posSemidef.isHermitian.eigenvalues i) ^ p :=
          Real.rpow_le_rpow_of_exponent_ge hpos h1 hp₁.le
  exact div_nonneg (Real.log_nonneg hge1) (by linarith)

/-- Concave tangent inequality for `t ↦ t^p` (`0 < p < 1`): for `s > 0` and `t ≥ 0`,
`t^p ≤ s^p + p * s^(p - 1) * (t - s)` (`main.tex:323-328`). -/
theorem rpow_le_tangent {p s t : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (ht : 0 ≤ t) :
    t ^ p ≤ s ^ p + p * s ^ (p - 1) * (t - s) := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rw [Real.zero_rpow hp₀.ne']
    have hsp : s ^ (p - 1) * s = s ^ p := by
      rw [← Real.rpow_add_one hs.ne', sub_add_cancel]
    have hcalc : s ^ p + p * s ^ (p - 1) * (0 - s) = (1 - p) * s ^ p := by
      calc
        s ^ p + p * s ^ (p - 1) * (0 - s) = s ^ p - p * (s ^ (p - 1) * s) := by ring
        _ = s ^ p - p * s ^ p := by rw [hsp]
        _ = (1 - p) * s ^ p := by ring
    rw [hcalc]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg hs.le p)
  · rcases lt_trichotomy s t with hst | rfl | hts
    · have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Icc s t) :=
        fun x hx ↦ (Real.continuousAt_rpow_const x p
          (Or.inl (lt_of_lt_of_le hs hx.1).ne')).continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ioo s t, HasDerivAt (fun x : ℝ ↦ x ^ p) (p * x ^ (p - 1)) x :=
        fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans hs hx.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ p)
        (fun x : ℝ ↦ p * x ^ (p - 1)) hst hcont hderiv
      have hc_le : c ^ (p - 1) ≤ s ^ (p - 1) :=
        Real.rpow_le_rpow_of_nonpos hs hc.1.le (by linarith)
      have h1 : (t ^ p - s ^ p) / (t - s) ≤ p * s ^ (p - 1) := by
        rw [← hslope]
        exact mul_le_mul_of_nonneg_left hc_le hp₀.le
      have hts_pos : 0 < t - s := sub_pos.mpr hst
      have h2 := (div_le_iff₀ hts_pos).mp h1
      linarith
    · simp
    · have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Icc t s) :=
        fun x hx ↦
          (Real.continuousAt_rpow_const x p
            (Or.inl (lt_of_lt_of_le htpos hx.1).ne')).continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ioo t s, HasDerivAt (fun x : ℝ ↦ x ^ p) (p * x ^ (p - 1)) x :=
        fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans htpos hx.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ p)
        (fun x : ℝ ↦ p * x ^ (p - 1)) hts hcont hderiv
      have hs_le : s ^ (p - 1) ≤ c ^ (p - 1) :=
        Real.rpow_le_rpow_of_nonpos (lt_trans htpos hc.1) hc.2.le (by linarith)
      have h1 : p * s ^ (p - 1) ≤ (s ^ p - t ^ p) / (s - t) := by
        rw [← hslope]
        exact mul_le_mul_of_nonneg_left hs_le hp₀.le
      have hst_pos : 0 < s - t := sub_pos.mpr hts
      have h2 := (le_div_iff₀ hst_pos).mp h1
      linarith

/-- **Lemma 5** (`lem:envelope`, `main.tex:315-344`): for `0 < p < 1`, `0 < ℓ`, `u + ℓ ≤ 1`,
and any ordered 3-element probability spectrum `λ₁ ≥ λ₂ ≥ λ₃` with `λ₁ ≤ u`, `λ₃ ≥ ℓ`, and
`λ₁ + λ₂ + λ₃ = 1`, we have `λ₁^p + λ₂^p + λ₃^p ≥ u^p + (1 - u - ℓ)^p + ℓ^p`. -/
theorem rpow_sum_three_ge_extreme {p ℓ u l₁ l₂ l₃ : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hℓ : 0 < ℓ) (hul : u + ℓ ≤ 1)
    (h12 : l₂ ≤ l₁) (h23 : l₃ ≤ l₂) (hl₁ : l₁ ≤ u) (hl₃ : ℓ ≤ l₃)
    (hsum : l₁ + l₂ + l₃ = 1) :
    u ^ p + (1 - u - ℓ) ^ p + ℓ ^ p ≤ l₁ ^ p + l₂ ^ p + l₃ ^ p := by
  have hl₃_pos : 0 < l₃ := lt_of_lt_of_le hℓ hl₃
  have hl₂_pos : 0 < l₂ := lt_of_lt_of_le hl₃_pos h23
  have hl₁_pos : 0 < l₁ := lt_of_lt_of_le hl₂_pos h12
  set e₁ : ℝ := u
  set e₂ : ℝ := 1 - u - ℓ
  set e₃ : ℝ := ℓ
  have he₁ : 0 ≤ e₁ := le_trans hl₁_pos.le hl₁
  have he₂ : 0 ≤ e₂ := by dsimp only [e₂]; linarith
  have he₃ : 0 ≤ e₃ := hℓ.le
  set c₁ : ℝ := p * l₁ ^ (p - 1)
  set c₂ : ℝ := p * l₂ ^ (p - 1)
  set c₃ : ℝ := p * l₃ ^ (p - 1)
  have ht₁ : c₁ * (l₁ - e₁) ≤ l₁ ^ p - e₁ ^ p := by
    have h := rpow_le_tangent hp₀ hp₁ hl₁_pos he₁
    linarith
  have ht₂ : c₂ * (l₂ - e₂) ≤ l₂ ^ p - e₂ ^ p := by
    have h := rpow_le_tangent hp₀ hp₁ hl₂_pos he₂
    linarith
  have ht₃ : c₃ * (l₃ - e₃) ≤ l₃ ^ p - e₃ ^ p := by
    have h := rpow_le_tangent hp₀ hp₁ hl₃_pos he₃
    linarith
  have hc12 : c₁ ≤ c₂ :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hl₂_pos h12 (by linarith)) hp₀.le
  have hc23 : c₂ ≤ c₃ :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hl₃_pos h23 (by linarith)) hp₀.le
  have hps1 : l₁ - e₁ ≤ 0 := by dsimp only [e₁]; linarith
  have hps2 : (l₁ + l₂) - (e₁ + e₂) ≤ 0 := by dsimp only [e₁, e₂]; linarith
  have hps3 : (l₁ + l₂ + l₃) - (e₁ + e₂ + e₃) = 0 := by dsimp only [e₁, e₂, e₃]; linarith
  have habel :
      c₁ * (l₁ - e₁) + c₂ * (l₂ - e₂) + c₃ * (l₃ - e₃) =
        (c₁ - c₂) * (l₁ - e₁) + (c₂ - c₃) * ((l₁ + l₂) - (e₁ + e₂)) +
          c₃ * ((l₁ + l₂ + l₃) - (e₁ + e₂ + e₃)) := by
    ring
  have hprod1 : 0 ≤ (c₁ - c₂) * (l₁ - e₁) := mul_nonneg_of_nonpos_of_nonpos (by linarith) hps1
  have hprod2 : 0 ≤ (c₂ - c₃) * ((l₁ + l₂) - (e₁ + e₂)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hps2
  have hsum_nonneg : 0 ≤ c₁ * (l₁ - e₁) + c₂ * (l₂ - e₂) + c₃ * (l₃ - e₃) := by
    rw [habel, hps3, mul_zero, add_zero]
    exact add_nonneg hprod1 hprod2
  linarith

/-- Combining eigenvalue bounds `[ℓ, u]` on a `3 × 3` density matrix `σ` with Lemma 5 yields
`u^p + (1 - u - ℓ)^p + ℓ^p ≤ Re Tr(σ^p)`. -/
theorem trace_rpow_ge_of_eigenvalue_bounds_fin3 {σ : Matrix (Fin 3) (Fin 3) ℂ}
    (hσ : IsDensityMatrix σ) {p ℓ u : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hℓ : 0 < ℓ) (hul : u + ℓ ≤ 1)
    (heig : ∀ j : Fin 3,
      ℓ ≤ hσ.posSemidef.isHermitian.eigenvalues j ∧
      hσ.posSemidef.isHermitian.eigenvalues j ≤ u) :
    u ^ p + (1 - u - ℓ) ^ p + ℓ ^ p ≤ ((σ ^ p).trace).re := by
  have hH : σ.IsHermitian := hσ.posSemidef.isHermitian
  rw [trace_rpow_re_eq_sum_eigenvalues hσ.posSemidef p]
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  let e : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := (Fin.castOrderIso hcard.symm).toEquiv
  have hperm :
      ∑ i : Fin 3, (hH.eigenvalues i) ^ p =
        (hH.eigenvalues₀ (e 0)) ^ p + (hH.eigenvalues₀ (e 1)) ^ p +
          (hH.eigenvalues₀ (e 2)) ^ p := by
    have hsum_eq : ∑ i : Fin 3, (hH.eigenvalues i) ^ p =
        ∑ k : Fin (Fintype.card (Fin 3)), (hH.eigenvalues₀ k) ^ p := by
      symm
      refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3))))
        (fun k ↦ (hH.eigenvalues₀ k) ^ p) (fun i ↦ (hH.eigenvalues i) ^ p) fun k ↦ ?_
      rw [hH.eigenvalues_apply_equivOfCardEq k]
    rw [hsum_eq, ← Fintype.sum_equiv e (fun i ↦ (hH.eigenvalues₀ (e i)) ^ p)
      (fun k ↦ (hH.eigenvalues₀ k) ^ p) (fun _ ↦ rfl), Fin.sum_univ_three]
  have hsum1 :
      hH.eigenvalues₀ (e 0) + hH.eigenvalues₀ (e 1) + hH.eigenvalues₀ (e 2) = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hσ.trace_eq_one] at htr
    have hre : ∑ i : Fin 3, hH.eigenvalues i = 1 := by
      have h := congrArg RCLike.re htr.symm
      simpa only [map_sum, RCLike.ofReal_re, RCLike.one_re] using h
    have hsum_eq : ∑ i : Fin 3, hH.eigenvalues i =
        ∑ k : Fin (Fintype.card (Fin 3)), hH.eigenvalues₀ k := by
      symm
      exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3))))
        hH.eigenvalues₀ hH.eigenvalues fun k ↦ (hH.eigenvalues_apply_equivOfCardEq k).symm
    rw [hsum_eq, ← Fintype.sum_equiv e (fun i ↦ hH.eigenvalues₀ (e i)) hH.eigenvalues₀
      (fun _ ↦ rfl), Fin.sum_univ_three] at hre
    exact hre
  have h12 : hH.eigenvalues₀ (e 1) ≤ hH.eigenvalues₀ (e 0) :=
    hH.eigenvalues₀_antitone (by change (0 : ℕ) ≤ 1; omega)
  have h23 : hH.eigenvalues₀ (e 2) ≤ hH.eigenvalues₀ (e 1) :=
    hH.eigenvalues₀_antitone (by change (1 : ℕ) ≤ 2; omega)
  have hb0 : hH.eigenvalues₀ (e 0) ≤ u := by
    rw [← hH.eigenvalues_apply_equivOfCardEq (e 0)]
    exact (heig _).2
  have hb2 : ℓ ≤ hH.eigenvalues₀ (e 2) := by
    rw [← hH.eigenvalues_apply_equivOfCardEq (e 2)]
    exact (heig _).1
  rw [hperm]
  exact rpow_sum_three_ge_extreme hp₀ hp₁ hℓ hul h12 h23 hb0 hb2 hsum1

end RenyiAndEnvelope

end Papers.arxiv_2608_17376
