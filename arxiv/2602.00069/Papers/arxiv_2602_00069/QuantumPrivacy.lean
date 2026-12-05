module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ailsa Robertson, Christian Schaffner,
   Sebastian R. Verschoor, "Integrity from Algebraic Manipulation Detection in Trusted-Repeater
   QKD Networks", arXiv:2602.00069, https://arxiv.org/abs/2602.00069. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumEntropy
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.Product
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Statistical Privacy Against Quantum Side Information and Multi-Link QKD Composition

Formalization of Section 2.3.1 (`def:statprivacyqsideinfo`), Section 2.3.2
(`def:collectivestatprivacyqsideinfo`), and Lemma 1 (`lem:nQKDsystems`, `main.tex:711-769`) of
Robertson, Schaffner, and Verschoor, *Integrity from Algebraic Manipulation Detection in
Trusted-Repeater QKD Networks* (`arXiv:2602.00069`), built directly on `Cslib.Quantum` density
matrices, trace distance, classical-quantum states, and POVM data processing from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2602_00069.cqStateXE`: classical-quantum state
  `ρ_{XE} = ∑_x P_X(x) |x⟩⟨x| ⊗ ρ_E^x` (`def:statprivacyqsideinfo`, `main.tex:714`).
* `Papers.arxiv_2602_00069.uniformClassicalState`: uniform classical state
  `ρ_U = ∑_x (1 / |X|) |x⟩⟨x|` (`main.tex:722`).
* `Papers.arxiv_2602_00069.reducedQuantumState`: reduced adversary state
  `ρ_E = ∑_x P_X(x) ρ_E^x` (`main.tex:723`).
* `Papers.arxiv_2602_00069.IsEpsPrivate`: `ε`-privacy against quantum side information
  `(1 / 2) ‖ρ_{XE} - ρ_U ⊗ ρ_E‖₁ ≤ ε` (`def:statprivacyqsideinfo`, `eq:trace_dist`).
* `Papers.arxiv_2602_00069.IsCollectiveEpsPrivate`: collective `ε`-privacy for `k` classical
  keys (`def:collectivestatprivacyqsideinfo`, `eq:trace_dist_k`).
* `Papers.arxiv_2602_00069.jointLinkState`: independent tensor-product conditional quantum state
  across a finite family of QKD links.

## Main results

* `Papers.arxiv_2602_00069.traceDistance_cqStateXE_eq_classicalQuantumState`: exact agreement
  with `Cslib.Quantum.classicalQuantumState` under register swap.
* `Papers.arxiv_2602_00069.traceNorm_kronecker`: multiplicativity of `Matrix.traceNorm` under
  Kronecker product.
* `Papers.arxiv_2602_00069.traceDistance_kronecker_le`: subadditivity of `traceDistance` under
  Kronecker products of density matrices.
* `Papers.arxiv_2602_00069.lem_nQKDsystems`: Lemma 1 (`lem:nQKDsystems`, `main.tex:760-769`),
  proving that `k` independent `ε`-private QKD links are collectively `k * ε`-private.
* `Papers.arxiv_2602_00069.lem_nQKDsystems_fintype`: general finite-index version for an
  arbitrary finite edge set `E` (with bound `|E| * ε`).
* `Papers.arxiv_2602_00069.abs_sum_effect_sub_le_traceDistance`: key-indexed quantum effect
  distinguishing bound connecting `IsEpsPrivate` to Game Hop 1 of Theorems 3 and 4.
-/

public section

namespace Papers.arxiv_2602_00069

open Matrix Finset Cslib.Quantum
open scoped Kronecker MatrixOrder ComplexOrder

/-! ### Classical-Quantum States and `ε`-Privacy (`def:statprivacyqsideinfo`) -/

section CQState

variable {X ι : Type*}

/-- Classical-quantum state `ρ_{XE} = ∑_x P_X(x) |x⟩⟨x| ⊗ ρ_E^x` (`main.tex:714`). -/
@[expose] noncomputable def cqStateXE [DecidableEq X] (p : PMF X) (ρ : X → Matrix ι ι ℂ) :
    Matrix (X × ι) (X × ι) ℂ :=
  fun (x, i) (y, j) ↦ if x = y then ((p x).toReal : ℂ) * ρ x i j else 0

/-- Uniform classical state `ρ_U = ∑_x (1 / |X|) |x⟩⟨x|` (`main.tex:722`). -/
@[expose] noncomputable def uniformClassicalState (X : Type*) [Fintype X] [DecidableEq X] :
    Matrix X X ℂ :=
  ((Fintype.card X : ℂ)⁻¹) • (1 : Matrix X X ℂ)

/-- Reduced quantum state `ρ_E = ∑_x P_X(x) ρ_E^x` (`main.tex:723`). -/
@[expose] noncomputable def reducedQuantumState [Fintype X] (p : PMF X) (ρ : X → Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  ∑ x : X, ((p x).toReal : ℂ) • ρ x

/-- The classical-quantum state `cqStateXE p ρ` equals `∑_x P_X(x) (|x⟩⟨x| ⊗ₖ ρ_E^x)`. -/
theorem cqStateXE_eq_sum_kronecker [Fintype X] [DecidableEq X]
    (p : PMF X) (ρ : X → Matrix ι ι ℂ) :
    cqStateXE p ρ = ∑ x : X, ((p x).toReal : ℂ) • (Matrix.single x x (1 : ℂ) ⊗ₖ ρ x) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [cqStateXE, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
    Matrix.single_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hzx
      simp only [hzx, false_and, ↓reduceIte, zero_mul, mul_zero]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · simp only [hxy, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hxz : z = x
    · subst hxz; simp [hxy]
    · simp [hxz]

/-- Entrywise formula for `ρ_U ⊗ₖ ρ_E`. -/
theorem uniformClassicalState_kronecker_apply [Fintype X] [DecidableEq X]
    (σ : Matrix ι ι ℂ) (x y : X) (i j : ι) :
    (uniformClassicalState X ⊗ₖ σ) (x, i) (y, j) =
      if x = y then ((Fintype.card X : ℂ)⁻¹) * σ i j else 0 := by
  simp only [uniformClassicalState, kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hxy : x = y <;> simp [hxy]

/-- Permutation matrix implementing an equivalence `e : α ≃ β` on finite index sets. -/
private def permMatrix {α β : Type*} [DecidableEq β] (e : α ≃ β) : Matrix α β ℂ :=
  fun a b ↦ if e a = b then 1 else 0

private theorem permMatrix_conjTranspose_mul_self {α β : Type*}
    [Fintype α] [DecidableEq β] (e : α ≃ β) :
    (permMatrix e)ᴴ * permMatrix e = 1 := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, conjTranspose_apply, permMatrix, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm b₁)]
  · by_cases h : b₁ = b₂ <;> simp [h]
  · intro a _ ha
    have hne : e a ≠ b₁ := fun h ↦ ha (by rw [← h, e.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem permMatrix_conj_apply {α β : Type*}
    [Fintype β] [DecidableEq β] (e : α ≃ β)
    (A : Matrix β β ℂ) (a₁ a₂ : α) :
    (permMatrix e * A * (permMatrix e)ᴴ) a₁ a₂ = A (e a₁) (e a₂) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, permMatrix]
  rw [Finset.sum_eq_single (e a₂)]
  · simp only [↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single (e a₁)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Reindexing both rows and columns by an equivalence `e : α ≃ β` preserves `traceDistance`. -/
theorem traceDistance_reindex {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (ρ σ : Matrix β β ℂ) :
    traceDistance (ρ.submatrix e e) (σ.submatrix e e) = traceDistance ρ σ := by
  have hrew (A : Matrix β β ℂ) : A.submatrix e e = densityConj (permMatrix e) A := by
    ext a₁ a₂
    simp only [Matrix.submatrix_apply, densityConj_apply, permMatrix_conj_apply]
  rw [hrew ρ, hrew σ]
  exact traceDistance_densityConj (permMatrix_conjTranspose_mul_self e) ρ σ

/-- Reindexing preserves `IsDensityMatrix`. -/
theorem isDensityMatrix_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {ρ : Matrix β β ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (ρ.submatrix e e) := by
  classical
  have hrew : ρ.submatrix e e = permMatrix e * ρ * (permMatrix e)ᴴ := by
    ext a₁ a₂
    simp only [Matrix.submatrix_apply, permMatrix_conj_apply]
  rw [hrew]
  exact hρ.conj_isometry (permMatrix_conjTranspose_mul_self e)

/-- `reducedQuantumState p ρ` agrees with `partialTraceRight (classicalQuantumState p ρ)`. -/
theorem reducedQuantumState_eq_partialTraceRight [Fintype X] [DecidableEq X]
    (p : PMF X) (ρ : X → Matrix ι ι ℂ) :
    reducedQuantumState p ρ = partialTraceRight (classicalQuantumState p ρ) := by
  rw [partialTraceRight_classicalQuantumState]
  rfl

/-- `reducedQuantumState p ρ` is a density matrix whenever each `ρ x` is a density matrix. -/
theorem isDensityMatrix_reducedQuantumState [Fintype X] [Fintype ι]
    (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    IsDensityMatrix (reducedQuantumState p ρ) := by
  classical
  rw [reducedQuantumState_eq_partialTraceRight]
  exact (isDensityMatrix_classicalQuantumState p hρ).partialTraceRight

/-- `cqStateXE p ρ` is a density matrix whenever each `ρ x` is a density matrix. -/
theorem isDensityMatrix_cqStateXE [Fintype X] [DecidableEq X] [Fintype ι]
    (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    IsDensityMatrix (cqStateXE p ρ) := by
  have hsub : cqStateXE p ρ = (classicalQuantumState p ρ).submatrix Prod.swap Prod.swap := by
    ext ⟨x, i⟩ ⟨y, j⟩
    simp only [cqStateXE, Matrix.submatrix_apply, Prod.swap_prod_mk, classicalQuantumState,
      Matrix.blockDiagonal_apply, Matrix.smul_apply, Complex.real_smul]
  rw [hsub]
  exact isDensityMatrix_reindex (Equiv.prodComm X ι) (isDensityMatrix_classicalQuantumState p hρ)

/-- `uniformClassicalState X ⊗ₖ σ` is a density matrix whenever `X` is nonempty and `σ` is a
density matrix. -/
theorem isDensityMatrix_uniformClassicalState_kronecker [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype ι] {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (uniformClassicalState X ⊗ₖ σ) := by
  have hsub : uniformClassicalState X ⊗ₖ σ =
      (classicalQuantumState (Cslib.Probability.PMF.uniformOfFintype X) (fun _ ↦ σ)).submatrix
        Prod.swap Prod.swap := by
    ext ⟨x, i⟩ ⟨y, j⟩
    simp only [uniformClassicalState_kronecker_apply, Matrix.submatrix_apply, Prod.swap_prod_mk,
      classicalQuantumState, Matrix.blockDiagonal_apply, Matrix.smul_apply, Complex.real_smul,
      Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hsub]
  exact isDensityMatrix_reindex (Equiv.prodComm X ι)
    (isDensityMatrix_classicalQuantumState _ (fun _ ↦ hσ))

/-- Exact register-swap equivalence between `cqStateXE` and
`Cslib.Quantum.classicalQuantumState`. -/
theorem traceDistance_cqStateXE_eq_classicalQuantumState [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι] (p : PMF X) (ρ : X → Matrix ι ι ℂ) :
    traceDistance (cqStateXE p ρ) (uniformClassicalState X ⊗ₖ reducedQuantumState p ρ) =
      traceDistance (classicalQuantumState p ρ)
        (classicalQuantumState (Cslib.Probability.PMF.uniformOfFintype X)
          (fun _ ↦ reducedQuantumState p ρ)) := by
  have h1 : cqStateXE p ρ = (classicalQuantumState p ρ).submatrix Prod.swap Prod.swap := by
    ext ⟨x, i⟩ ⟨y, j⟩
    simp only [cqStateXE, Matrix.submatrix_apply, Prod.swap_prod_mk, classicalQuantumState,
      Matrix.blockDiagonal_apply, Matrix.smul_apply, Complex.real_smul]
  have h2 : uniformClassicalState X ⊗ₖ reducedQuantumState p ρ =
      (classicalQuantumState (Cslib.Probability.PMF.uniformOfFintype X)
        (fun _ ↦ reducedQuantumState p ρ)).submatrix Prod.swap Prod.swap := by
    ext ⟨x, i⟩ ⟨y, j⟩
    simp only [uniformClassicalState_kronecker_apply, Matrix.submatrix_apply, Prod.swap_prod_mk,
      classicalQuantumState, Matrix.blockDiagonal_apply, Matrix.smul_apply, Complex.real_smul,
      Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [h1, h2]
  exact traceDistance_reindex (Equiv.prodComm X ι) _ _

/-- **Definition 3** (`def:statprivacyqsideinfo`, `eq:trace_dist`, `main.tex:711-725`):
a classical-quantum state `ρ_{XE} = ∑_x P_X(x) |x⟩⟨x| ⊗ ρ_E^x` is `ε`-private against quantum
side information iff `(1 / 2) ‖ρ_{XE} - ρ_U ⊗ ρ_E‖₁ ≤ ε`. -/
@[expose] def IsEpsPrivate [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    (p : PMF X) (ρ : X → Matrix ι ι ℂ) (ε : ℝ) : Prop :=
  traceDistance (cqStateXE p ρ) (uniformClassicalState X ⊗ₖ reducedQuantumState p ρ) ≤ ε

/-- **Definition 4** (`def:collectivestatprivacyqsideinfo`, `eq:trace_dist_k`,
`main.tex:744-758`): collective `ε`-privacy against quantum side information for `k` classical
variables `X^k = (X₁, ..., X_k)`. -/
@[expose] def IsCollectiveEpsPrivate [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    (k : ℕ) (p : PMF (Fin k → X)) (ρ : (Fin k → X) → Matrix ι ι ℂ) (ε : ℝ) : Prop :=
  IsEpsPrivate p ρ ε

/-- On `Fin k → X`, `uniformClassicalState (Fin k → X)` assigns uniform weight `1 / |X|^k` to
each tuple `x^k`, matching `main.tex:755`. -/
theorem uniformClassicalState_fin_apply [Fintype X] [DecidableEq X]
    (k : ℕ) (x y : Fin k → X) :
    uniformClassicalState (Fin k → X) x y =
      if x = y then ((Fintype.card X : ℂ) ^ k)⁻¹ else 0 := by
  simp only [uniformClassicalState, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  by_cases h : x = y <;> simp [h]

end CQState

/-! ### Multiplicativity of Trace Norm and Subadditivity under Kronecker Products -/

section KroneckerTraceNorm

/-- Kronecker product of two positive semidefinite finite complex matrices is positive
semidefinite. -/
theorem posSemidef_kronecker {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  let P := CFC.sqrt A
  let Q := CFC.sqrt B
  have hP : Pᴴ = P := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hQ : Qᴴ = Q := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hPP : Pᴴ * P = A := by rw [hP]; exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hQQ : Qᴴ * Q = B := by rw [hQ]; exact CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hrew : A ⊗ₖ B = (P ⊗ₖ Q)ᴴ * (P ⊗ₖ Q) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hPP, hQQ]
  rw [hrew]
  exact posSemidef_conjTranspose_mul_self (P ⊗ₖ Q)

/-- Trace of a Kronecker product is the product of the traces. -/
theorem trace_kronecker_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Multiplicativity of the trace norm under Kronecker product**:
`(A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm`. -/
theorem traceNorm_kronecker {m n p q : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype q] [DecidableEq q] (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  unfold Matrix.traceNorm
  let P := CFC.sqrt (Aᴴ * A)
  let Q := CFC.sqrt (Bᴴ * B)
  have hP : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hQ : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsqrt : CFC.sqrt ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) = P ⊗ₖ Q := by
    apply CFC.sqrt_unique _ (posSemidef_kronecker hP hQ).nonneg
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self B).nonneg]
  rw [hsqrt, trace_kronecker_eq, Complex.mul_re]
  have hPi : P.trace.im = 0 := (Complex.nonneg_iff.mp hP.trace_nonneg).2.symm
  have hQi : Q.trace.im = 0 := (Complex.nonneg_iff.mp hQ.trace_nonneg).2.symm
  rw [hPi, hQi, mul_zero, sub_zero]

/-- Any density matrix has trace norm `1`. -/
theorem traceNorm_eq_one_of_isDensityMatrix {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : IsDensityMatrix ρ) : ρ.traceNorm = 1 := by
  unfold Matrix.traceNorm
  have hsqrt : CFC.sqrt (ρᴴ * ρ) = ρ := by
    apply CFC.sqrt_unique _ hρ.posSemidef.nonneg
    rw [hρ.posSemidef.isHermitian.eq]
  rw [hsqrt, hρ.trace_eq_one, Complex.one_re]

private theorem kronecker_sub_left {m n : Type*} (A₁ A₂ : Matrix m m ℂ) (B : Matrix n n ℂ) :
    A₁ ⊗ₖ B - A₂ ⊗ₖ B = (A₁ - A₂) ⊗ₖ B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [sub_mul]

private theorem kronecker_sub_right {m n : Type*} (A : Matrix m m ℂ) (B₁ B₂ : Matrix n n ℂ) :
    A ⊗ₖ B₁ - A ⊗ₖ B₂ = A ⊗ₖ (B₁ - B₂) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [mul_sub]

/-- Tensoring on the right by a fixed density matrix preserves trace distance. -/
theorem traceDistance_kronecker_right {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A₁ A₂ : Matrix m m ℂ) {B : Matrix n n ℂ}
    (hB : IsDensityMatrix B) :
    traceDistance (A₁ ⊗ₖ B) (A₂ ⊗ₖ B) = traceDistance A₁ A₂ := by
  unfold traceDistance
  rw [kronecker_sub_left, traceNorm_kronecker, traceNorm_eq_one_of_isDensityMatrix hB, mul_one]

/-- Tensoring on the left by a fixed density matrix preserves trace distance. -/
theorem traceDistance_kronecker_left {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℂ} (hA : IsDensityMatrix A)
    (B₁ B₂ : Matrix n n ℂ) :
    traceDistance (A ⊗ₖ B₁) (A ⊗ₖ B₂) = traceDistance B₁ B₂ := by
  unfold traceDistance
  rw [kronecker_sub_right, traceNorm_kronecker, traceNorm_eq_one_of_isDensityMatrix hA, one_mul]

/-- **Subadditivity of trace distance under tensor products of density matrices**:
`D(A₁ ⊗ B₁, A₂ ⊗ B₂) ≤ D(A₁, A₂) + D(B₁, B₂)`. -/
theorem traceDistance_kronecker_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A₁ A₂ : Matrix m m ℂ} {B₁ B₂ : Matrix n n ℂ}
    (hA₂ : IsDensityMatrix A₂) (hB₁ : IsDensityMatrix B₁) :
    traceDistance (A₁ ⊗ₖ B₁) (A₂ ⊗ₖ B₂) ≤ traceDistance A₁ A₂ + traceDistance B₁ B₂ := by
  calc
    traceDistance (A₁ ⊗ₖ B₁) (A₂ ⊗ₖ B₂)
        ≤ traceDistance (A₁ ⊗ₖ B₁) (A₂ ⊗ₖ B₁) + traceDistance (A₂ ⊗ₖ B₁) (A₂ ⊗ₖ B₂) :=
      traceDistance_triangle _ _ _
    _ = traceDistance A₁ A₂ + traceDistance B₁ B₂ := by
      rw [traceDistance_kronecker_right A₁ A₂ hB₁, traceDistance_kronecker_left hA₂ B₁ B₂]

end KroneckerTraceNorm

/-! ### Lemma 1 (`lem:nQKDsystems`): Composition of Independent QKD Links -/

section MultiLinkQKD

/-- Joint tensor-product conditional quantum state across a finite family of independent QKD links
indexed by `E`. -/
@[expose] noncomputable def jointLinkState {E X : Type*} [Fintype E]
    {ι : E → Type*} (ρ : ∀ r : E, X → Matrix (ι r) (ι r) ℂ)
    (x : E → X) : Matrix (∀ r : E, ι r) (∀ r : E, ι r) ℂ :=
  fun u v ↦ ∏ r : E, ρ r (x r) (u r) (v r)

/-- Product of density matrices across `Fin k` is a density matrix. -/
private theorem isDensityMatrix_prod_aux :
    ∀ {k : ℕ} {ι : Fin k → Type*} [∀ r, Fintype (ι r)]
      (σ : ∀ r : Fin k, Matrix (ι r) (ι r) ℂ),
      (∀ r, IsDensityMatrix (σ r)) →
      IsDensityMatrix (fun (u v : ∀ r : Fin k, ι r) ↦ ∏ r : Fin k, σ r (u r) (v r))
  | 0, ι, _, σ, _ => by
    classical
    have hone : (fun (u v : ∀ r : Fin 0, ι r) ↦ (∏ r : Fin 0, σ r (u r) (v r) : ℂ)) =
        (1 : Matrix (∀ r : Fin 0, ι r) (∀ r : Fin 0, ι r) ℂ) := by
      ext u v
      have huv : u = v := Subsingleton.elim u v
      simp [huv, Matrix.one_apply]
    rw [hone]
    refine ⟨Matrix.PosSemidef.one, ?_⟩
    simp [Matrix.trace]
  | k + 1, ι, _, σ, hσ => by
    let e : (∀ r : Fin (k + 1), ι r) ≃ ι 0 × (∀ r : Fin k, ι r.succ) :=
      ⟨fun u ↦ (u 0, fun r ↦ u r.succ),
       fun p r ↦ Fin.cases p.1 p.2 r,
       fun u ↦ by funext r; refine Fin.cases rfl (fun _ ↦ rfl) r,
       fun ⟨_, _⟩ ↦ rfl⟩
    let M₁ : Matrix (ι 0) (ι 0) ℂ := σ 0
    let M₂ : Matrix (∀ r : Fin k, ι r.succ) (∀ r : Fin k, ι r.succ) ℂ :=
      fun u v ↦ ∏ r : Fin k, σ r.succ (u r) (v r)
    have hM₂ : IsDensityMatrix M₂ := isDensityMatrix_prod_aux (fun r ↦ σ r.succ) (fun r ↦ hσ r.succ)
    have hK : IsDensityMatrix (M₁ ⊗ₖ M₂) :=
      ⟨posSemidef_kronecker (hσ 0).posSemidef hM₂.posSemidef, by
        rw [trace_kronecker_eq, (hσ 0).trace_eq_one, hM₂.trace_eq_one, mul_one]⟩
    have hsub : (fun (u v : ∀ r : Fin (k + 1), ι r) ↦ ∏ r : Fin (k + 1), σ r (u r) (v r)) =
        (M₁ ⊗ₖ M₂).submatrix e e := by
      ext u v
      simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, M₁, M₂, Fin.prod_univ_succ]
      rfl
    rw [hsub]
    exact isDensityMatrix_reindex e hK

/-- For independent links, `jointLinkState` is a density matrix for every key tuple `x`. -/
theorem isDensityMatrix_jointLinkState {E X : Type*} [Fintype E] [DecidableEq E]
    {ι : E → Type*} [∀ r, Fintype (ι r)]
    (ρ : ∀ r : E, X → Matrix (ι r) (ι r) ℂ) (hρ : ∀ r x, IsDensityMatrix (ρ r x))
    (x : E → X) : IsDensityMatrix (jointLinkState ρ x) := by
  let eE : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  let eIdx : (∀ r : E, ι r) ≃ (∀ j : Fin (Fintype.card E), ι (eE.symm j)) :=
    Equiv.piCongrLeft' (fun r ↦ ι r) eE
  let M : Matrix (∀ j : Fin (Fintype.card E), ι (eE.symm j))
      (∀ j : Fin (Fintype.card E), ι (eE.symm j)) ℂ :=
    fun u v ↦ ∏ j : Fin (Fintype.card E), ρ (eE.symm j) (x (eE.symm j)) (u j) (v j)
  have hsub : jointLinkState ρ x = M.submatrix eIdx eIdx := by
    ext u v
    simp only [jointLinkState, M, eIdx]
    exact (Equiv.prod_comp eE.symm fun r ↦ ρ r (x r) (u r) (v r)).symm
  rw [hsub]
  exact isDensityMatrix_reindex eIdx
    (isDensityMatrix_prod_aux (fun j ↦ ρ (eE.symm j) (x (eE.symm j))) fun j ↦ hρ _ _)

/-- **Lemma 1** (`lem:nQKDsystems`, `main.tex:760-769`): in a QKD network with `k` independent QKD
links whose individual classical-quantum states are `ε`-private (`def:statprivacyqsideinfo`), the
overall collective state is `k * ε`-private (`def:collectivestatprivacyqsideinfo`). -/
theorem lem_nQKDsystems {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X] :
    ∀ {k : ℕ} {ι : Fin k → Type*} [∀ r, Fintype (ι r)] [∀ r, DecidableEq (ι r)]
      (p : Fin k → PMF X) (ρ : ∀ r : Fin k, X → Matrix (ι r) (ι r) ℂ)
      (_hρ : ∀ r x, IsDensityMatrix (ρ r x))
      {ε : ℝ} (_hpriv : ∀ r : Fin k, IsEpsPrivate (p r) (ρ r) ε),
      IsCollectiveEpsPrivate k (Cslib.Probability.PMF.pi p) (jointLinkState ρ) ((k : ℝ) * ε)
  | 0, ι, _, _, p, ρ, _, ε, _ => by
    unfold IsCollectiveEpsPrivate IsEpsPrivate
    have heq : cqStateXE (Cslib.Probability.PMF.pi p) (jointLinkState ρ) =
        uniformClassicalState (Fin 0 → X) ⊗ₖ
          reducedQuantumState (Cslib.Probability.PMF.pi p) (jointLinkState ρ) := by
      ext ⟨x, u⟩ ⟨y, v⟩
      have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp only [cqStateXE, uniformClassicalState_kronecker_apply, ↓reduceIte,
        reducedQuantumState, jointLinkState, Cslib.Probability.PMF.pi_apply,
        Finset.univ_eq_empty, Finset.prod_empty, ENNReal.toReal_one, Complex.ofReal_one,
        Fintype.card_unique, Nat.cast_one, inv_one, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [heq, traceDistance_self]
    simp
  | k + 1, ι, _, _, p, ρ, hρ, ε, hpriv => by
    unfold IsCollectiveEpsPrivate IsEpsPrivate
    let p₀ : PMF X := p 0
    let ρ₀ : X → Matrix (ι 0) (ι 0) ℂ := ρ 0
    let p' : Fin k → PMF X := fun r ↦ p r.succ
    let ρ' : ∀ r : Fin k, X → Matrix (ι r.succ) (ι r.succ) ℂ := fun r ↦ ρ r.succ
    let e : ((Fin (k + 1) → X) × (∀ r : Fin (k + 1), ι r)) ≃
        (X × ι 0) × ((Fin k → X) × (∀ r : Fin k, ι r.succ)) :=
      ⟨fun ⟨x, u⟩ ↦ ((x 0, u 0), (fun r ↦ x r.succ, fun r ↦ u r.succ)),
       fun ⟨⟨x₀, u₀⟩, ⟨xr, ur⟩⟩ ↦ (Fin.cases x₀ xr, fun r ↦ Fin.cases u₀ ur r),
       fun ⟨x, u⟩ ↦ Prod.ext (funext fun r ↦ Fin.cases rfl (fun _ ↦ rfl) r)
         (funext fun r ↦ Fin.cases rfl (fun _ ↦ rfl) r),
       fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
    have hcq : cqStateXE (Cslib.Probability.PMF.pi p) (jointLinkState ρ) =
        (cqStateXE p₀ ρ₀ ⊗ₖ cqStateXE (Cslib.Probability.PMF.pi p') (jointLinkState ρ')).submatrix
          e e := by
      ext ⟨x, u⟩ ⟨y, v⟩
      simp only [cqStateXE, Matrix.submatrix_apply, kroneckerMap_apply, e, Equiv.coe_fn_mk,
        p₀, ρ₀, p', ρ', jointLinkState, Cslib.Probability.PMF.pi_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, Fin.prod_univ_succ, ENNReal.toReal_mul, Complex.ofReal_mul]
        ring
      · have hne : ¬ (x 0 = y 0 ∧ (fun r : Fin k ↦ x r.succ) = fun r ↦ y r.succ) := by
          rintro ⟨h0, hs⟩
          apply hxy
          funext r
          exact Fin.cases h0 (fun r' ↦ congrFun hs r') r
        by_cases h0 : x 0 = y 0
        · have hs : (fun r : Fin k ↦ x r.succ) ≠ fun r ↦ y r.succ := fun hs ↦ hne ⟨h0, hs⟩
          simp [hxy, h0, hs]
        · simp [hxy, h0]
    have hred (u v : ∀ r : Fin (k + 1), ι r) :
        reducedQuantumState (Cslib.Probability.PMF.pi p) (jointLinkState ρ) u v =
          reducedQuantumState p₀ ρ₀ (u 0) (v 0) *
            reducedQuantumState (Cslib.Probability.PMF.pi p') (jointLinkState ρ')
              (fun r ↦ u r.succ) (fun r ↦ v r.succ) := by
      simp only [reducedQuantumState, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        jointLinkState, Cslib.Probability.PMF.pi_apply, p₀, ρ₀, p', ρ']
      let eX : (Fin (k + 1) → X) ≃ X × (Fin k → X) :=
        ⟨fun x ↦ (x 0, fun r ↦ x r.succ),
         fun q ↦ Fin.cases q.1 q.2,
         fun x ↦ funext fun r ↦ Fin.cases rfl (fun _ ↦ rfl) r,
         fun ⟨_, _⟩ ↦ rfl⟩
      rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xr _ ↦ ?_
      have h0 : eX.symm (x₀, xr) 0 = x₀ := rfl
      have hs : ∀ r : Fin k, eX.symm (x₀, xr) r.succ = xr r := fun _ ↦ rfl
      simp only [Fin.prod_univ_succ, h0, hs, ENNReal.toReal_mul, Complex.ofReal_mul]
      ring
    have hideal : uniformClassicalState (Fin (k + 1) → X) ⊗ₖ
          reducedQuantumState (Cslib.Probability.PMF.pi p) (jointLinkState ρ) =
        ((uniformClassicalState X ⊗ₖ reducedQuantumState p₀ ρ₀) ⊗ₖ
          (uniformClassicalState (Fin k → X) ⊗ₖ
            reducedQuantumState (Cslib.Probability.PMF.pi p') (jointLinkState ρ'))).submatrix
          e e := by
      ext ⟨x, u⟩ ⟨y, v⟩
      simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk]
      rw [uniformClassicalState_kronecker_apply, kroneckerMap_apply,
        uniformClassicalState_kronecker_apply, uniformClassicalState_kronecker_apply, hred]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, Fintype.card_fun, Fintype.card_fin, pow_succ', Nat.cast_mul,
          Nat.cast_pow, mul_inv]
        ring
      · have hne : ¬ (x 0 = y 0 ∧ (fun r : Fin k ↦ x r.succ) = fun r ↦ y r.succ) := by
          rintro ⟨h0, hs⟩
          apply hxy
          funext r
          exact Fin.cases h0 (fun r' ↦ congrFun hs r') r
        by_cases h0 : x 0 = y 0
        · have hs : (fun r : Fin k ↦ x r.succ) ≠ fun r ↦ y r.succ := fun hs ↦ hne ⟨h0, hs⟩
          simp only [hxy, h0, hs, ↓reduceIte, mul_zero]
        · simp only [hxy, h0, ↓reduceIte, zero_mul]
    rw [hcq, hideal, traceDistance_reindex e]
    have hA₂ : IsDensityMatrix (uniformClassicalState X ⊗ₖ reducedQuantumState p₀ ρ₀) :=
      isDensityMatrix_uniformClassicalState_kronecker
        (isDensityMatrix_reducedQuantumState p₀ (hρ 0))
    have hB₁ : IsDensityMatrix (cqStateXE (Cslib.Probability.PMF.pi p') (jointLinkState ρ')) :=
      isDensityMatrix_cqStateXE _ (isDensityMatrix_jointLinkState ρ' fun r x ↦ hρ r.succ x)
    have htri := traceDistance_kronecker_le (A₁ := cqStateXE p₀ ρ₀) hA₂ hB₁
      (B₂ := uniformClassicalState (Fin k → X) ⊗ₖ
        reducedQuantumState (Cslib.Probability.PMF.pi p') (jointLinkState ρ'))
    have h0 := hpriv 0
    have hih := lem_nQKDsystems p' ρ' (fun r x ↦ hρ r.succ x) (fun r ↦ hpriv r.succ)
    unfold IsCollectiveEpsPrivate IsEpsPrivate at hih
    unfold IsEpsPrivate at h0
    have hcast : ((k + 1 : ℕ) : ℝ) * ε = ε + (k : ℝ) * ε := by push_cast; ring
    linarith

/-- Finite-index generalization of Lemma 1 (`lem:nQKDsystems`): for any finite set `E` of
independent `ε`-private QKD links (such as the `∑_i ℓ_i` edges of a trusted-repeater network),
the joint classical-quantum state is `|E| * ε`-private. -/
theorem lem_nQKDsystems_fintype {E X : Type*} [Fintype E] [DecidableEq E]
    [Fintype X] [Nonempty X] [DecidableEq X]
    {ι : E → Type*} [∀ r, Fintype (ι r)] [∀ r, DecidableEq (ι r)]
    (p : E → PMF X) (ρ : ∀ r : E, X → Matrix (ι r) (ι r) ℂ)
    (hρ : ∀ r x, IsDensityMatrix (ρ r x))
    {ε : ℝ} (hpriv : ∀ r : E, IsEpsPrivate (p r) (ρ r) ε) :
    IsEpsPrivate (Cslib.Probability.PMF.pi p) (jointLinkState ρ) ((Fintype.card E : ℝ) * ε) := by
  let eE : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  let pFin : Fin (Fintype.card E) → PMF X := fun j ↦ p (eE.symm j)
  let ρFin : ∀ j : Fin (Fintype.card E), X → Matrix (ι (eE.symm j)) (ι (eE.symm j)) ℂ :=
    fun j ↦ ρ (eE.symm j)
  let eX : (E → X) ≃ (Fin (Fintype.card E) → X) := Equiv.arrowCongr eE (Equiv.refl X)
  let eIdx : (∀ r : E, ι r) ≃ (∀ j : Fin (Fintype.card E), ι (eE.symm j)) :=
    Equiv.piCongrLeft' (fun r ↦ ι r) eE
  let e : ((E → X) × (∀ r : E, ι r)) ≃
      ((Fin (Fintype.card E) → X) × (∀ j : Fin (Fintype.card E), ι (eE.symm j))) :=
    Equiv.prodCongr eX eIdx
  have hcq : cqStateXE (Cslib.Probability.PMF.pi p) (jointLinkState ρ) =
      (cqStateXE (Cslib.Probability.PMF.pi pFin) (jointLinkState ρFin)).submatrix e e := by
    ext ⟨x, u⟩ ⟨y, v⟩
    simp only [cqStateXE, Matrix.submatrix_apply, e, Equiv.prodCongr_apply, Prod.map_apply,
      jointLinkState, Cslib.Probability.PMF.pi_apply, pFin, ρFin, eX, eIdx]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have hp : (∏ r : E, p r (x r)) =
          ∏ j : Fin (Fintype.card E), p (eE.symm j) (x (eE.symm j)) :=
        (Equiv.prod_comp eE.symm fun r ↦ p r (x r)).symm
      have hρeq : (∏ r : E, ρ r (x r) (u r) (v r)) =
          ∏ j : Fin (Fintype.card E),
            ρ (eE.symm j) (x (eE.symm j)) (u (eE.symm j)) (v (eE.symm j)) :=
        (Equiv.prod_comp eE.symm fun r ↦ ρ r (x r) (u r) (v r)).symm
      simp only [Equiv.arrowCongr_apply, Equiv.piCongrLeft'_apply, hp, hρeq]
      rfl
    · have hxy' : Equiv.arrowCongr eE (Equiv.refl X) x ≠
          Equiv.arrowCongr eE (Equiv.refl X) y := fun h ↦ hxy (eX.injective h)
      simp only [hxy, hxy', ↓reduceIte]
  have hred (u v : ∀ r : E, ι r) :
      reducedQuantumState (Cslib.Probability.PMF.pi p) (jointLinkState ρ) u v =
        reducedQuantumState (Cslib.Probability.PMF.pi pFin) (jointLinkState ρFin)
          (eIdx u) (eIdx v) := by
    simp only [reducedQuantumState, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      jointLinkState, Cslib.Probability.PMF.pi_apply, pFin, ρFin, eIdx]
    rw [← Equiv.sum_comp eX.symm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hp : (∏ r : E, p r (eX.symm x r)) = ∏ j : Fin (Fintype.card E), p (eE.symm j) (x j) :=
      (Equiv.prod_comp eE.symm fun r ↦ p r (eX.symm x r)).symm.trans
        (Finset.prod_congr rfl fun j _ ↦ by simp [eX])
    have hρeq : (∏ r : E, ρ r (eX.symm x r) (u r) (v r)) =
        ∏ j : Fin (Fintype.card E),
          ρ (eE.symm j) (x j) (u (eE.symm j)) (v (eE.symm j)) :=
      (Equiv.prod_comp eE.symm fun r ↦ ρ r (eX.symm x r) (u r) (v r)).symm.trans
        (Finset.prod_congr rfl fun j _ ↦ by simp [eX])
    simp only [Equiv.piCongrLeft'_apply, hp, hρeq]
  have hideal : uniformClassicalState (E → X) ⊗ₖ
        reducedQuantumState (Cslib.Probability.PMF.pi p) (jointLinkState ρ) =
      (uniformClassicalState (Fin (Fintype.card E) → X) ⊗ₖ
        reducedQuantumState (Cslib.Probability.PMF.pi pFin) (jointLinkState ρFin)).submatrix
        e e := by
    ext ⟨x, u⟩ ⟨y, v⟩
    simp only [uniformClassicalState_kronecker_apply, Matrix.submatrix_apply, e,
      Equiv.prodCongr_apply, Prod.map_apply, hred]
    have hcard : Fintype.card (E → X) = Fintype.card (Fin (Fintype.card E) → X) :=
      Fintype.card_congr eX
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, hcard]
    · have hxy' : eX x ≠ eX y := fun h ↦ hxy (eX.injective h)
      simp only [hxy, hxy', ↓reduceIte]
  unfold IsEpsPrivate
  rw [hcq, hideal, traceDistance_reindex e]
  exact lem_nQKDsystems pFin ρFin (fun j x ↦ hρ (eE.symm j) x) (fun j ↦ hpriv (eE.symm j))

end MultiLinkQKD

/-! ### Key-Indexed Quantum Effect Distinguishing Bound (Game Hop 1 Engine) -/

section DistinguishingBound

variable {K ι : Type*}

/-- Block-diagonal matrix on `K × ι` placing `M k` in the `(k, k)` block. -/
private def blockDiagLeft [DecidableEq K] (M : K → Matrix ι ι ℂ) : Matrix (K × ι) (K × ι) ℂ :=
  fun (k₁, i) (k₂, j) ↦ if k₁ = k₂ then M k₁ i j else 0

private theorem posSemidef_blockDiagLeft [Finite K] [DecidableEq K] [Finite ι]
    {M : K → Matrix ι ι ℂ} (hM : ∀ k, (M k).PosSemidef) :
    (blockDiagLeft M).PosSemidef := by
  have hsub : blockDiagLeft M = (Matrix.blockDiagonal M).submatrix Prod.swap Prod.swap := by
    ext ⟨k₁, i⟩ ⟨k₂, j⟩
    simp only [blockDiagLeft, Matrix.submatrix_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
  rw [hsub]
  exact (Matrix.posSemidef_blockDiagonal hM).submatrix Prod.swap

/-- Two-outcome POVM on `K × ι` measuring a key-indexed family of quantum effects `E k` on the
quantum register `ι` controlled by the classical key `k : K`. -/
noncomputable def keyControlledPOVM [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (E : K → Matrix ι ι ℂ)
    (hE0 : ∀ k, (E k).PosSemidef) (hE1 : ∀ k, (1 - E k).PosSemidef) : POVM Bool (K × ι) where
  effect b := bif b then blockDiagLeft E else blockDiagLeft (fun k ↦ 1 - E k)
  posSemidef b := by
    cases b
    · exact posSemidef_blockDiagLeft hE1
    · exact posSemidef_blockDiagLeft hE0
  sum_effect := by
    rw [Fintype.sum_bool]
    ext ⟨k₁, i⟩ ⟨k₂, j⟩
    simp only [Bool.cond_true, Bool.cond_false, Matrix.add_apply, blockDiagLeft,
      Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hk : k₁ = k₂
    · subst hk; simp [add_sub_cancel]
    · simp [hk]

/-- **POVM distinguishing bound for `IsEpsPrivate`** (used for Game Hop 1 of Theorems 3 and 4):
for any classical-quantum state `(p, ρ)` and any key-indexed family of effects `0 ≤ E k ≤ 1`,
replacing `(p, ρ)` by the ideal uniform-and-independent state `(U_K, ρ_E)` changes the acceptance
probability by at most `traceDistance (cqStateXE p ρ) (ρ_U ⊗ ρ_E)`. -/
theorem abs_sum_effect_sub_le_traceDistance [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι] (p : PMF K) {ρ : K → Matrix ι ι ℂ}
    (hρ : ∀ k, IsDensityMatrix (ρ k))
    (E : K → Matrix ι ι ℂ) (hE0 : ∀ k, (E k).PosSemidef) (hE1 : ∀ k, (1 - E k).PosSemidef) :
    |(∑ k : K, (p k).toReal * (E k * ρ k).trace.re) -
        ∑ k : K, (Fintype.card K : ℝ)⁻¹ * (E k * reducedQuantumState p ρ).trace.re| ≤
      traceDistance (cqStateXE p ρ) (uniformClassicalState K ⊗ₖ reducedQuantumState p ρ) := by
  let M := keyControlledPOVM E hE0 hE1
  have hbound := M.abs_sum_densityProb_sub_le_traceDistance {true}
    (isDensityMatrix_cqStateXE p hρ)
    (isDensityMatrix_uniformClassicalState_kronecker (isDensityMatrix_reducedQuantumState p hρ))
  simp only [Finset.sum_singleton] at hbound
  have hreal : M.densityProb (cqStateXE p ρ) true =
      ∑ k : K, (p k).toReal * (E k * ρ k).trace.re := by
    simp only [POVM.densityProb, M, keyControlledPOVM, Bool.cond_true, Matrix.trace,
      Matrix.diag_apply, Fintype.sum_prod_type, Matrix.mul_apply, blockDiagLeft, cqStateXE,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner (i : ι) :
        (∑ k' : K, ∑ j : ι, (if k = k' then E k i j else 0) *
          if k' = k then ((p k').toReal : ℂ) * ρ k' j i else 0) =
        ((p k).toReal : ℂ) * ∑ j : ι, E k i j * ρ k j i := by
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk', zero_mul]
      · intro h; exact absurd (Finset.mem_univ k) h
    have htr :
        (∑ i : ι, ∑ k' : K, ∑ j : ι, (if k = k' then E k i j else 0) *
            if k' = k then ((p k').toReal : ℂ) * ρ k' j i else 0) =
          ((p k).toReal : ℂ) * ∑ i : ι, ∑ j : ι, E k i j * ρ k j i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hinner i
    have hre := congrArg Complex.re htr
    rw [Complex.re_ofReal_mul] at hre
    simpa only [Complex.re_sum] using hre
  have hideal : M.densityProb (uniformClassicalState K ⊗ₖ reducedQuantumState p ρ) true =
      ∑ k : K, (Fintype.card K : ℝ)⁻¹ * (E k * reducedQuantumState p ρ).trace.re := by
    simp only [POVM.densityProb, M, keyControlledPOVM, Bool.cond_true, Matrix.trace,
      Matrix.diag_apply, Fintype.sum_prod_type, Matrix.mul_apply, blockDiagLeft,
      uniformClassicalState_kronecker_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner (i : ι) :
        (∑ k' : K, ∑ j : ι, (if k = k' then E k i j else 0) *
          if k' = k then ((Fintype.card K : ℂ)⁻¹) * reducedQuantumState p ρ j i else 0) =
        (((Fintype.card K : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ j : ι, E k i j * reducedQuantumState p ρ j i := by
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, Finset.mul_sum, Complex.ofReal_inv, Complex.ofReal_natCast]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk', zero_mul]
      · intro h; exact absurd (Finset.mem_univ k) h
    have htr :
        (∑ i : ι, ∑ k' : K, ∑ j : ι, (if k = k' then E k i j else 0) *
            if k' = k then ((Fintype.card K : ℂ)⁻¹) * reducedQuantumState p ρ j i else 0) =
          (((Fintype.card K : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ i : ι, ∑ j : ι, E k i j * reducedQuantumState p ρ j i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hinner i
    have hre := congrArg Complex.re htr
    rw [Complex.re_ofReal_mul] at hre
    simpa only [Complex.re_sum] using hre
  rw [hreal, hideal] at hbound
  exact hbound

/-- A uniformly random key paired with a key-independent quantum state `σ` is `0`-private. -/
theorem isEpsPrivate_uniform_const (G : Type) [Fintype G] [Nonempty G] [DecidableEq G]
    {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ) :
    IsEpsPrivate (Cslib.Probability.PMF.uniformOfFintype G) (fun _ ↦ σ) 0 := by
  unfold IsEpsPrivate
  have hred : reducedQuantumState (Cslib.Probability.PMF.uniformOfFintype G) (fun _ ↦ σ) = σ := by
    unfold reducedQuantumState
    rw [← Finset.sum_smul]
    have hsum : (∑ x : G, ((Cslib.Probability.PMF.uniformOfFintype G x).toReal : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, Cslib.Probability.PMF.sum_toReal, Complex.ofReal_one]
    rw [hsum, one_smul]
  have heq : cqStateXE (Cslib.Probability.PMF.uniformOfFintype G) (fun _ ↦ σ) =
      uniformClassicalState G ⊗ₖ σ := by
    ext ⟨x, u⟩ ⟨y, v⟩
    simp only [cqStateXE, uniformClassicalState_kronecker_apply,
      Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hred, heq, traceDistance_self]

end DistinguishingBound

end Papers.arxiv_2602_00069
