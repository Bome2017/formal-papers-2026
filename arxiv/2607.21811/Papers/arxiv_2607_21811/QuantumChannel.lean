module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyoon Ragavan, "Efficient Unclonable
   Encryption from Pauli Eigenstates", arXiv:2607.21811, https://arxiv.org/abs/2607.21811.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Papers.arxiv_2607_21811.PauliSpace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.Bell
import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Channels, Choi-Jamiołkowski Isomorphism, and Unclonable Encryption Scheme

Formalization of Sections 3.2 ("Choi-Jamiołkowski Isomorphism"), 3.3 ("One-Time Secure Unclonable
Encryption"), 4 ("The Unclonable Encryption Scheme"), and 4.1 ("The Pauli Instantiation") of
*Efficient Unclonable Encryption from Pauli Eigenstates* (`arXiv:2607.21811`).

## Main definitions

* `Papers.arxiv_2607_21811.tensorId`: action of `Φ ⊗ id_κ` on bipartite matrices.
* `Papers.arxiv_2607_21811.IsCompletelyPositive` and
  `Papers.arxiv_2607_21811.QuantumChannel`: CPTP maps between finite-dimensional complex
  matrix algebras.
* `Papers.arxiv_2607_21811.choiMatrix`: normalized Choi-Jamiołkowski state `J(Φ)`.
* `Papers.arxiv_2607_21811.SplittingAttack` and `Papers.arxiv_2607_21811.cloningWinProb`:
  one-time unclonable encryption splitting attack and joint winning probability (Eq. 5).
* `Papers.arxiv_2607_21811.ReflectionEnsemble`, `ReflectionEnsemble.encState`,
  `ReflectionEnsemble.decPOVM`, and `pauliReflectionEnsemble`: Construction 1 (`con:pauli`) and
  its Pauli instantiation.

## Main results

* `Papers.arxiv_2607_21811.isDensityMatrix_choiMatrix`: `J(Φ)` is a valid density matrix for
  any quantum channel `Φ`.
* `Papers.arxiv_2607_21811.trace_mul_apply_eq_card_mul_trace_conj_choi`: Lemma 3.5
  (`lem:CIprojector`), `Tr[P Φ(Q)] = d · Tr[(P ⊗ Q̄) J(Φ)]` for Hermitian `Q`.
* `Papers.arxiv_2607_21811.ReflectionEnsemble.isDensityMatrix_encState` and
  `Papers.arxiv_2607_21811.ReflectionEnsemble.perfectlyCorrect`: Lemma 4.1 (`lem:correctness`).
* `Papers.arxiv_2607_21811.pauliEncState_eq_singleQubitMixture` and
  `Papers.arxiv_2607_21811.pauliDecEffect_eq_singleQubitParitySum`: Section 4.1 single-qubit
  eigenstate preparation and parity measurement identities.
-/

public section

namespace Papers.arxiv_2607_21811

open Matrix Cslib.BitString Cslib.Quantum
open scoped ComplexOrder Kronecker

/-! ### Quantum Channels and Choi-Jamiołkowski Isomorphism (Section 3.2) -/

section TensorId

variable {ιA ιB ιC : Type*}

/-- The action `(Φ ⊗ id_κ)(M)` of a linear map `Φ : L(H_A) → L(H_B)` tensored with the
identity on an ancilla register `κ`. -/
def tensorId (Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) (κ : Type*)
    (M : Matrix (ιA × κ) (ιA × κ) ℂ) : Matrix (ιB × κ) (ιB × κ) ℂ :=
  Matrix.of fun p q => Φ (Matrix.of fun a₁ a₂ => M (a₁, p.2) (a₂, q.2)) p.1 q.1

theorem tensorId_apply (Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) (κ : Type*)
    (M : Matrix (ιA × κ) (ιA × κ) ℂ) (b₁ b₂ : ιB) (k₁ k₂ : κ) :
    tensorId Φ κ M (b₁, k₁) (b₂, k₂) =
      Φ (Matrix.of fun a₁ a₂ => M (a₁, k₁) (a₂, k₂)) b₁ b₂ := by
  rfl

theorem tensorId_kronecker (Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) (κ : Type*)
    (A : Matrix ιA ιA ℂ) (B : Matrix κ κ ℂ) :
    tensorId Φ κ (A ⊗ₖ B) = Φ A ⊗ₖ B := by
  ext ⟨b₁, k₁⟩ ⟨b₂, k₂⟩
  rw [tensorId_apply, kroneckerMap_apply]
  have hslice : (Matrix.of fun a₁ a₂ => (A ⊗ₖ B) (a₁, k₁) (a₂, k₂)) = B k₁ k₂ • A := by
    ext a₁ a₂
    simp [kroneckerMap_apply, mul_comm]
  rw [hslice, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem tensorId_comp (Ψ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιC ιC ℂ)
    (Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) (κ : Type*)
    (M : Matrix (ιA × κ) (ιA × κ) ℂ) :
    tensorId (Ψ.comp Φ) κ M = tensorId Ψ κ (tensorId Φ κ M) := by
  ext ⟨c₁, k₁⟩ ⟨c₂, k₂⟩
  rfl

theorem tensorId_id (κ : Type*) (M : Matrix (ιA × κ) (ιA × κ) ℂ) :
    tensorId (LinearMap.id : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιA ιA ℂ) κ M = M := by
  ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
  rfl

/-- A linear map `Φ : L(H_A) → L(H_B)` is completely positive if `(Φ ⊗ id_k)` preserves
positive semidefiniteness for every finite ancilla dimension `k : ℕ`. -/
def IsCompletelyPositive (Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) : Prop :=
  ∀ (k : ℕ) (M : Matrix (ιA × Fin k) (ιA × Fin k) ℂ),
    M.PosSemidef → (tensorId Φ (Fin k) M).PosSemidef

/-- Complete positivity transfers to any finite ancilla index type `κ`. -/
theorem IsCompletelyPositive.tensorId_posSemidef
    {Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ} (hΦ : IsCompletelyPositive Φ)
    {κ : Type*} [Finite κ] {M : Matrix (ιA × κ) (ιA × κ) ℂ} (hM : M.PosSemidef) :
    (tensorId Φ κ M).PosSemidef := by
  have _ : Fintype κ := Fintype.ofFinite κ
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let eA : ιA × Fin (Fintype.card κ) ≃ ιA × κ := Equiv.prodCongr (Equiv.refl ιA) e.symm
  let eB : ιB × κ ≃ ιB × Fin (Fintype.card κ) := Equiv.prodCongr (Equiv.refl ιB) e
  have hM' : (M.submatrix eA eA).PosSemidef := hM.submatrix eA
  have hres := hΦ (Fintype.card κ) (M.submatrix eA eA) hM'
  have hsub : tensorId Φ κ M = (tensorId Φ (Fin (Fintype.card κ)) (M.submatrix eA eA)).submatrix
      eB eB := by
    ext ⟨b₁, k₁⟩ ⟨b₂, k₂⟩
    simp only [tensorId_apply, Matrix.submatrix_apply, eB, eA, Equiv.prodCongr_apply,
      Equiv.refl_apply, Prod.map_apply, Equiv.symm_apply_apply]
  rw [hsub]
  exact hres.submatrix eB

/-- Every completely positive map is positive. -/
theorem IsCompletelyPositive.posSemidef
    {Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ} (hΦ : IsCompletelyPositive Φ)
    {M : Matrix ιA ιA ℂ} (hM : M.PosSemidef) : (Φ M).PosSemidef := by
  have hM' : (M ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef :=
    hM.kronecker Matrix.PosSemidef.one
  have hT := hΦ 1 (M ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) hM'
  rw [tensorId_kronecker] at hT
  have hsub : Φ M = (Φ M ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)).submatrix
      (fun b => (b, (0 : Fin 1))) (fun b => (b, (0 : Fin 1))) := by
    ext b₁ b₂
    simp [kroneckerMap_apply]
  rw [hsub]
  exact hT.submatrix _

end TensorId

section Channels

/-- A quantum channel (CPTP map) `Φ : L(H_A) → L(H_B)` between finite-dimensional complex
matrix algebras. -/
@[ext]
structure QuantumChannel (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] where
  /-- Underlying `ℂ`-linear map on operators. -/
  toLinearMap : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ
  /-- Complete positivity of `toLinearMap`. -/
  completelyPositive : IsCompletelyPositive toLinearMap
  /-- Trace preservation: `Tr(Φ(X)) = Tr(X)`. -/
  tracePreserving : ∀ X : Matrix ιA ιA ℂ, (toLinearMap X).trace = X.trace

variable {ιA ιB ιC : Type*}
  [Fintype ιA] [DecidableEq ιA]
  [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- Quantum channels map density operators to density operators. -/
theorem QuantumChannel.isDensityMatrix_apply (Φ : QuantumChannel ιA ιB)
    {ρ : Matrix ιA ιA ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Φ.toLinearMap ρ) :=
  ⟨Φ.completelyPositive.posSemidef hρ.posSemidef, by rw [Φ.tracePreserving, hρ.trace_eq_one]⟩

/-- Composition of quantum channels. -/
def QuantumChannel.comp (Ψ : QuantumChannel ιB ιC) (Φ : QuantumChannel ιA ιB) :
    QuantumChannel ιA ιC where
  toLinearMap := Ψ.toLinearMap.comp Φ.toLinearMap
  completelyPositive k M hM := by
    rw [tensorId_comp]
    exact Ψ.completelyPositive k _ (Φ.completelyPositive k M hM)
  tracePreserving X := by
    simp only [LinearMap.comp_apply, Ψ.tracePreserving, Φ.tracePreserving]

/-- The identity quantum channel. -/
def QuantumChannel.id (ι : Type*) [Fintype ι] [DecidableEq ι] : QuantumChannel ι ι where
  toLinearMap := LinearMap.id
  completelyPositive k M hM := by simpa [tensorId_id] using hM
  tracePreserving _ := rfl

/-- The isometric conjugation quantum channel `ρ ↦ V ρ Vᴴ` for an isometry `Vᴴ V = 1`. -/
noncomputable def QuantumChannel.ofIsometry (V : Matrix ιB ιA ℂ) (hV : Vᴴ * V = 1) :
    QuantumChannel ιA ιB where
  toLinearMap := densityConj V
  completelyPositive k M hM := by
    have hconj : tensorId (densityConj V) (Fin k) M =
        (V ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * M *
          (V ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ := by
      ext ⟨b₁, j₁⟩ ⟨b₂, j₂⟩
      rw [tensorId_apply, densityConj_apply]
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_kronecker,
        conjTranspose_one, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Matrix.of_apply]
    rw [hconj]
    exact hM.mul_mul_conjTranspose_same (V ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))
  tracePreserving X := by
    rw [densityConj_apply, Matrix.trace_mul_cycle, hV, Matrix.one_mul]

/-- The unitary conjugation quantum channel `ρ ↦ U ρ Uᴴ`. -/
noncomputable def QuantumChannel.ofUnitary (U : Matrix ιA ιA ℂ)
    (hU : U ∈ Matrix.unitaryGroup ιA ℂ) : QuantumChannel ιA ιA :=
  QuantumChannel.ofIsometry U (Matrix.mem_unitaryGroup_iff'.mp hU)

theorem QuantumChannel.comp_apply (Ψ : QuantumChannel ιB ιC) (Φ : QuantumChannel ιA ιB)
    (X : Matrix ιA ιA ℂ) :
    (Ψ.comp Φ).toLinearMap X = Ψ.toLinearMap (Φ.toLinearMap X) := by
  rfl

theorem QuantumChannel.ofIsometry_apply (V : Matrix ιB ιA ℂ) (hV : Vᴴ * V = 1)
    (X : Matrix ιA ιA ℂ) :
    (QuantumChannel.ofIsometry V hV).toLinearMap X = V * X * Vᴴ :=
  densityConj_apply V X

theorem QuantumChannel.ofUnitary_apply (U : Matrix ιA ιA ℂ) (hU : U ∈ Matrix.unitaryGroup ιA ℂ)
    (X : Matrix ιA ιA ℂ) :
    (QuantumChannel.ofUnitary U hU).toLinearMap X = U * X * Uᴴ :=
  densityConj_apply U X

end Channels

section Choi

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]

/-- The normalized Choi-Jamiołkowski operator
`J(Φ) = (1 / d) ∑_{i, j} Φ(|i⟩⟨j|) ⊗ |i⟩⟨j| ∈ L(H_B ⊗ H_A)` (Section 3.2). -/
noncomputable def choiMatrix (Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) :
    Matrix (ιB × ιA) (ιB × ιA) ℂ :=
  ((Fintype.card ιA : ℂ)⁻¹) •
    ∑ i : ιA, ∑ j : ιA, Φ (Matrix.single i j 1) ⊗ₖ Matrix.single i j 1

theorem choiMatrix_apply (Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ)
    (b₁ b₂ : ιB) (a₁ a₂ : ιA) :
    choiMatrix Φ (b₁, a₁) (b₂, a₂) =
      (Fintype.card ιA : ℂ)⁻¹ * Φ (Matrix.single a₁ a₂ 1) b₁ b₂ := by
  simp only [choiMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, kroneckerMap_apply,
    Matrix.single_apply]
  congr 1
  rw [Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single a₂]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hi]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `J(Φ) = (Φ ⊗ id_A)(|Ω⟩⟨Ω| / d)` where `|Ω⟩ / √d` is the maximally entangled state. -/
theorem choiMatrix_eq_tensorId_maxEntangled
    (Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) :
    choiMatrix Φ = tensorId Φ ιA (pureState (maxEntangled ιA)) := by
  ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
  rw [choiMatrix_apply, tensorId_apply]
  have hslice : (Matrix.of fun x y : ιA => pureState (maxEntangled ιA) (x, a₁) (y, a₂)) =
      ((Fintype.card ιA : ℂ)⁻¹) • Matrix.single a₁ a₂ (1 : ℂ) := by
    ext x y
    rw [Matrix.of_apply, pureState_apply, maxEntangled_apply, maxEntangled_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    by_cases hx : x = a₁ <;> by_cases hy : y = a₂
    · subst hx; subst hy
      simp only [↓reduceIte, and_self, mul_one, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
        Complex.ofReal_inv, Complex.ofReal_natCast]
    · simp [hx, hy, Ne.symm hy]
    · simp [hx, hy, Ne.symm hx]
    · simp [hx, hy, Ne.symm hx]
  rw [hslice, map_smul, Matrix.smul_apply, smul_eq_mul]

/-- The normalized Choi state `J(Φ)` of any quantum channel `Φ` on a nonempty register
is a valid density operator (Section 3.2). -/
theorem isDensityMatrix_choiMatrix [Fintype ιB] [DecidableEq ιB] [Nonempty ιA]
    (Φ : QuantumChannel ιA ιB) :
    IsDensityMatrix (choiMatrix Φ.toLinearMap) := by
  constructor
  · rw [choiMatrix_eq_tensorId_maxEntangled]
    exact Φ.completelyPositive.tensorId_posSemidef (posSemidef_pureState _)
  · rw [Matrix.trace, Fintype.sum_prod_type]
    have hsum : ∀ b : ιB, ∑ a : ιA, (choiMatrix Φ.toLinearMap) (b, a) (b, a) =
        (Fintype.card ιA : ℂ)⁻¹ * ∑ a : ιA, Φ.toLinearMap (Matrix.single a a 1) b b := by
      intro b
      simp_rw [choiMatrix_apply, ← Finset.mul_sum]
    simp_rw [Matrix.diag_apply, hsum, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have htr : ∀ a : ιA, ∑ b : ιB, Φ.toLinearMap (Matrix.single a a 1) b b = 1 := by
      intro a
      change (Φ.toLinearMap (Matrix.single a a 1)).trace = 1
      rw [Φ.tracePreserving, Matrix.trace_single_eq_same]
    simp_rw [htr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard : (Fintype.card ιA : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact inv_mul_cancel₀ hcard

/-- General transpose form of **Lemma 3.5 (`lem:CIprojector`)**: for any linear map `Φ` and
operators `P ∈ L(H_B)`, `Q ∈ L(H_A)`, `Tr[P Φ(Q)] = d · Tr[(P ⊗ Qᵀ) J(Φ)]`. -/
theorem trace_mul_apply_eq_card_mul_trace_transpose_choi [Fintype ιB] [Nonempty ιA]
    (Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ)
    (P : Matrix ιB ιB ℂ) (Q : Matrix ιA ιA ℂ) :
    (P * Φ Q).trace = (Fintype.card ιA : ℂ) * ((P ⊗ₖ Qᵀ) * choiMatrix Φ).trace := by
  have hQ : Q = ∑ i : ιA, ∑ j : ιA, Q i j • Matrix.single i j (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hcard : (Fintype.card ιA : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hLHS : (P * Φ Q).trace =
      ∑ i : ιA, ∑ j : ιA, Q i j * (P * Φ (Matrix.single i j 1)).trace := by
    conv_lhs => rw [hQ]
    simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul]
  have hRHS : (Fintype.card ιA : ℂ) * ((P ⊗ₖ Qᵀ) * choiMatrix Φ).trace =
      ∑ i : ιA, ∑ j : ιA, Q i j * (P * Φ (Matrix.single i j 1)).trace := by
    rw [choiMatrix, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hcard, one_mul]
    simp only [Matrix.mul_sum, Matrix.trace_sum, ← mul_kronecker_mul, Matrix.trace_kronecker]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have htrQ : (Qᵀ * Matrix.single i j (1 : ℂ)).trace = Q i j := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.single_apply,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        refine Finset.sum_eq_zero fun l _ => ?_
        simp [hk.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [htrQ, mul_comm]
  rw [hLHS, hRHS]

/-- **Lemma 3.5 (`lem:CIprojector`)**: for any linear map `Φ : L(H_A) → L(H_B)` and any
Hermitian operator `Q ∈ L(H_A)` (and operator `P ∈ L(H_B)`),
`Tr[P Φ(Q)] = d · Tr[(P ⊗ Q̄) J(Φ)]`. -/
theorem trace_mul_apply_eq_card_mul_trace_conj_choi [Fintype ιB] [Nonempty ιA]
    (Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ)
    (P : Matrix ιB ιB ℂ) {Q : Matrix ιA ιA ℂ} (hQ : Q.IsHermitian) :
    (P * Φ Q).trace = (Fintype.card ιA : ℂ) * ((P ⊗ₖ Q.map star) * choiMatrix Φ).trace := by
  have hconj_eq_trans : Q.map star = Qᵀ := by
    ext i j
    have hij := congrFun (congrFun hQ.eq j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply] using hij
  rw [hconj_eq_trans]
  exact trace_mul_apply_eq_card_mul_trace_transpose_choi Φ P Q

end Choi

/-! ### Unclonable Encryption Splitting Attacks & Construction 1 (Sections 3.3 & 4) -/

section Attack

/-- A general information-theoretic splitting attack `(Φ, {D^B_θ}, {D^C_θ})` against a
one-bit unclonable encryption scheme with key space `Θ` and ciphertext register `ιA`. -/
structure SplittingAttack (Θ ιA ιB ιC : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC] where
  /-- Key-independent splitting channel `Φ : L(H_A) → L(H_B ⊗ H_C)`. -/
  cloner : QuantumChannel ιA (ιB × ιC)
  /-- Bob's key-dependent binary POVM `{D^B_{θ, a}}`. -/
  bob : Θ → POVM Bool ιB
  /-- Charlie's key-dependent binary POVM `{D^C_{θ, a}}`. -/
  charlie : Θ → POVM Bool ιC

variable {Θ ιA ιB ιC : Type*}
  [Fintype Θ] [Fintype ιA] [DecidableEq ιA]
  [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]

/-- The joint cloning success probability of a splitting attack against an encryption family
`ρ_{θ, a}` (Equation `eq:security-game`, Section 3.3):
`(1 / (2 |Θ|)) ∑_{θ ∈ Θ} ∑_{a ∈ {0, 1}} Tr[(D^B_{θ, a} ⊗ D^C_{θ, a}) Φ(ρ_{θ, a})]`. -/
noncomputable def cloningWinProb (enc : Θ → Bool → Matrix ιA ιA ℂ)
    (atk : SplittingAttack Θ ιA ιB ιC) : ℝ :=
  (2 * (Fintype.card Θ : ℝ))⁻¹ *
    ∑ θ : Θ, ∑ a : Bool,
      (((atk.bob θ).effect a ⊗ₖ (atk.charlie θ).effect a) *
        atk.cloner.toLinearMap (enc θ a)).trace.re

/-- `cloningWinProb` expressed via `Cslib.Quantum.POVM.densityProb` of the product POVM. -/
theorem cloningWinProb_eq_sum_densityProb (enc : Θ → Bool → Matrix ιA ιA ℂ)
    (atk : SplittingAttack Θ ιA ιB ιC) :
    cloningWinProb enc atk =
      (2 * (Fintype.card Θ : ℝ))⁻¹ *
        ∑ θ : Θ, ∑ a : Bool,
          ((atk.bob θ).kronecker (atk.charlie θ)).densityProb
            (atk.cloner.toLinearMap (enc θ a)) (a, a) := by
  rfl

end Attack

section Scheme

/-- An ensemble `{Q_θ : θ ∈ Θ}` of traceless Hermitian reflections on `ℂ^{ιA}`
(Construction 1, `con:pauli`). -/
structure ReflectionEnsemble (Θ ιA : Type*) [Fintype ιA] [DecidableEq ιA] where
  /-- The reflection `Q_θ` associated to key `θ`. -/
  op : Θ → Matrix ιA ιA ℂ
  /-- Each `Q_θ` is Hermitian. -/
  isHermitian : ∀ θ, (op θ).IsHermitian
  /-- Each `Q_θ` is a reflection (`Q_θ^2 = I`). -/
  mul_self : ∀ θ, op θ * op θ = 1
  /-- Each `Q_θ` is traceless (`Tr(Q_θ) = 0`). -/
  trace_zero : ∀ θ, (op θ).trace = 0

variable {Θ ιA : Type*} [Fintype ιA] [DecidableEq ιA]

/-- The orthogonal projector `E_{θ, a} = (1 / 2)(I + (-1)^a Q_θ)` onto the `(-1)^a` eigenspace
of `Q_θ`. -/
noncomputable def ReflectionEnsemble.eigenProj (E : ReflectionEnsemble Θ ιA)
    (θ : Θ) (a : Bool) : Matrix ιA ιA ℂ :=
  (2 : ℂ)⁻¹ • (1 + (signVal a : ℂ) • E.op θ)

/-- The encrypted ciphertext state `ρ_{θ, a} = (1 / d)(I + (-1)^a Q_θ)` of Construction 1
(Equation `eq:encryption-state`). -/
noncomputable def ReflectionEnsemble.encState (E : ReflectionEnsemble Θ ιA)
    (θ : Θ) (a : Bool) : Matrix ιA ιA ℂ :=
  ((Fintype.card ιA : ℂ)⁻¹) • (1 + (signVal a : ℂ) • E.op θ)

/-- The decryption POVM of Construction 1, measuring the reflection `Q_θ`. -/
noncomputable def ReflectionEnsemble.decPOVM (E : ReflectionEnsemble Θ ιA)
    (θ : Θ) : POVM Bool ιA :=
  POVM.ofObservable (E.op θ) (E.isHermitian θ) (E.mul_self θ)

theorem ReflectionEnsemble.decPOVM_effect (E : ReflectionEnsemble Θ ιA)
    (θ : Θ) (a : Bool) :
    (E.decPOVM θ).effect a = E.eigenProj θ a := by
  rw [decPOVM, POVM.ofObservable_effect, eigenProj]
  cases a
  · simp [signVal_false]
  · simp [signVal_true, sub_eq_add_neg]

theorem ReflectionEnsemble.eigenProj_isHermitian (E : ReflectionEnsemble Θ ιA)
    (θ : Θ) (a : Bool) : (E.eigenProj θ a).IsHermitian := by
  rw [eigenProj, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, (E.isHermitian θ).eq]
  simp

theorem ReflectionEnsemble.eigenProj_mul_self (E : ReflectionEnsemble Θ ιA)
    (θ : Θ) (a : Bool) : E.eigenProj θ a * E.eigenProj θ a = E.eigenProj θ a := by
  have hsq : (signVal a : ℂ) * (signVal a : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self a
  rw [eigenProj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.one_mul, smul_smul, hsq, one_smul, E.mul_self θ]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem ReflectionEnsemble.eigenProj_posSemidef (E : ReflectionEnsemble Θ ιA)
    (θ : Θ) (a : Bool) : (E.eigenProj θ a).PosSemidef := by
  have hmul : (E.eigenProj θ a)ᴴ * E.eigenProj θ a = E.eigenProj θ a := by
    rw [(E.eigenProj_isHermitian θ a).eq, E.eigenProj_mul_self]
  rw [← hmul]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem ReflectionEnsemble.encState_eq_smul_eigenProj (E : ReflectionEnsemble Θ ιA)
    (θ : Θ) (a : Bool) :
    E.encState θ a = (2 / (Fintype.card ιA : ℂ)) • E.eigenProj θ a := by
  rw [encState, eigenProj, smul_smul]
  congr 1
  ring

theorem ReflectionEnsemble.two_smul_eigenProj (E : ReflectionEnsemble Θ ιA)
    (θ : Θ) (a : Bool) :
    (2 : ℂ) • E.eigenProj θ a = 1 + (signVal a : ℂ) • E.op θ := by
  rw [eigenProj, smul_smul]
  norm_num

theorem ReflectionEnsemble.encState_transpose (E : ReflectionEnsemble Θ ιA)
    (θ : Θ) (a : Bool) :
    (E.encState θ a)ᵀ = ((Fintype.card ιA : ℂ)⁻¹) • (1 + (signVal a : ℂ) • (E.op θ)ᵀ) := by
  rw [encState, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul]

/-- **Lemma 4.1 (`lem:correctness`), part 1**: for every `θ ∈ Θ` and `a ∈ {0, 1}`,
`ρ_{θ, a}` is a density operator. -/
theorem ReflectionEnsemble.isDensityMatrix_encState [Nonempty ιA]
    (E : ReflectionEnsemble Θ ιA) (θ : Θ) (a : Bool) :
    IsDensityMatrix (E.encState θ a) := by
  constructor
  · rw [E.encState_eq_smul_eigenProj]
    have hnn : (0 : ℝ) ≤ 2 / (Fintype.card ιA : ℝ) := by positivity
    have hs := (E.eigenProj_posSemidef θ a).smul hnn
    have heq : (2 / (Fintype.card ιA : ℝ)) • E.eigenProj θ a =
        (2 / (Fintype.card ιA : ℂ)) • E.eigenProj θ a := by
      ext i j; simp [Complex.real_smul]
    rwa [heq] at hs
  · rw [encState, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul,
      E.trace_zero θ, smul_zero, add_zero, smul_eq_mul]
    have hcard : (Fintype.card ιA : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact inv_mul_cancel₀ hcard

/-- **Lemma 4.1 (`lem:correctness`), part 2**: Construction 1 is perfectly correct — measuring
`ρ_{θ, a}` with the decryption POVM for `Q_θ` returns `a` with probability `1`. -/
theorem ReflectionEnsemble.perfectlyCorrect [Nonempty ιA]
    (E : ReflectionEnsemble Θ ιA) (θ : Θ) (a : Bool) :
    (E.decPOVM θ).densityProb (E.encState θ a) a = 1 := by
  rw [POVM.densityProb, E.decPOVM_effect, E.encState_eq_smul_eigenProj, Matrix.mul_smul,
    E.eigenProj_mul_self, ← E.encState_eq_smul_eigenProj,
    (E.isDensityMatrix_encState θ a).trace_eq_one, Complex.one_re]

/-- Equivalent PMF formulation of Lemma 4.1 (`lem:correctness`): the decryption outcome
distribution on `ρ_{θ, a}` is `PMF.pure a`. -/
theorem ReflectionEnsemble.measureDensity_encState [Nonempty ιA]
    (E : ReflectionEnsemble Θ ιA) (θ : Θ) (a : Bool) :
    (E.decPOVM θ).measureDensity (E.encState θ a) (E.isDensityMatrix_encState θ a) =
      PMF.pure a := by
  ext b
  rw [POVM.measureDensity_apply, PMF.pure_apply]
  by_cases h : b = a
  · subst h
    simp [E.perfectlyCorrect]
  · simp only [h, ↓reduceIte]
    have h0 : (E.decPOVM θ).densityProb (E.encState θ a) b = 0 := by
      have hsum := (E.decPOVM θ).sum_densityProb (E.encState θ a)
      rw [(E.isDensityMatrix_encState θ a).trace_eq_one, Complex.one_re] at hsum
      have hnn := (E.decPOVM θ).densityProb_nonneg (E.isDensityMatrix_encState θ a).posSemidef b
      have hpa := E.perfectlyCorrect θ a
      cases a <;> cases b <;> simp_all
    simp [h0]

/-- The Pauli instantiation of Construction 1 (Section 4.1), with key space `Θ_n` of all
`4^n - 1` non-identity phase-free Hermitian Paulis. -/
noncomputable def pauliReflectionEnsemble (n : ℕ) :
    ReflectionEnsemble (NonIdPauliLabel n) (Fin n → Bool) where
  op θ := pauliOp θ.1
  isHermitian θ := pauliOp_isHermitian θ.1
  mul_self θ := pauliOp_mul_self θ.1
  trace_zero θ := trace_pauliOp_of_ne_zero θ.2

theorem pauliReflectionEnsemble_op (n : ℕ) (θ : NonIdPauliLabel n) :
    (pauliReflectionEnsemble n).op θ = pauliOp θ.1 := by
  rfl

end Scheme

/-! ### Single-Qubit Eigenstate Preparation & Parity Decryption (Section 4.1) -/

section SingleQubitFactorization

/-- Support `S = {i : θ_i ≠ I}` of a Pauli label `v = (x, z)`. -/
def pauliSupport {n : ℕ} (v : PauliLabel n) : Finset (Fin n) :=
  Finset.univ.filter fun j => v.1 j = true ∨ v.2 j = true

theorem mem_pauliSupport {n : ℕ} {v : PauliLabel n} {j : Fin n} :
    j ∈ pauliSupport v ↔ v.1 j = true ∨ v.2 j = true := by
  simp [pauliSupport]

theorem pauliSupport_nonempty {n : ℕ} (θ : NonIdPauliLabel n) :
    (pauliSupport θ.1).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply θ.2
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · have hj : j ∉ pauliSupport θ.1 := by rw [h]; simp
    simp only [pauliSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    cases hx : θ.1.1 j
    · rfl
    · exact (hj.1 hx).elim
  · have hj : j ∉ pauliSupport θ.1 := by rw [h]; simp
    simp only [pauliSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    cases hz : θ.1.2 j
    · rfl
    · exact (hj.2 hz).elim

/-- The single-qubit `(-1)^s` eigenprojector `(I + (-1)^s P^{(1)}_{(x, z)}) / 2`. -/
noncomputable def singleQubitEigenProj (x z s : Bool) : Matrix Bool Bool ℂ :=
  (2 : ℂ)⁻¹ • (1 + (signVal s : ℂ) • singleQubitPauli x z)

/-- Single-qubit product state for sign assignment `σ : Fin n → Bool`: prepares the
`(-1)^{σ_j}` eigenstate of `P_j` on coordinates `j ∈ S`, and the maximally mixed state `I/2`
outside `S` (Section 4.1). -/
noncomputable def singleQubitProductState {n : ℕ} (v : PauliLabel n) (σ : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y y' =>
    ∏ j : Fin n,
      if j ∈ pauliSupport v then singleQubitEigenProj (v.1 j) (v.2 j) (σ j) (y j) (y' j)
      else ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)) (y j) (y' j)

/-- The set of sign assignments `σ : pauliSupport v → Bool` with parity `∑_{j ∈ S} σ_j = a`. -/
def paritySignConfigs {n : ℕ} (v : PauliLabel n) (a : Bool) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter fun σ =>
    (∀ j, j ∉ pauliSupport v → σ j = false) ∧ (∑ j ∈ pauliSupport v, σ j) = a

/-- Combinatorial core of Section 4.1: summing `∏_{j ∈ S} (A_j + (-1)^{σ_j} B_j)` over all
sign assignments on `S` with fixed parity `a` cancels all proper nonempty subsets of `S`. -/
private theorem sum_parity_prod_add_sign {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty)
    (a : Bool) (A B : Fin n → ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
        (∀ j, j ∉ S → σ j = false) ∧ (∑ j ∈ S, σ j) = a),
      ∏ j ∈ S, (A j + (signVal (σ j) : ℂ) * B j) =
    (2 : ℂ) ^ (S.card - 1) * (∏ j ∈ S, A j + (signVal a : ℂ) * ∏ j ∈ S, B j) := by
  classical
  let C := Finset.univ.filter (fun σ : Fin n → Bool =>
    (∀ j, j ∉ S → σ j = false) ∧ (∑ j ∈ S, σ j) = a)
  have hexp : ∀ σ : Fin n → Bool,
      ∏ j ∈ S, (A j + (signVal (σ j) : ℂ) * B j) =
        ∑ T ∈ S.powerset, (∏ j ∈ T, (signVal (σ j) : ℂ)) *
          ((∏ j ∈ T, B j) * ∏ j ∈ S \ T, A j) := by
    intro σ
    simp_rw [add_comm (A _)]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  rcases hS with ⟨j0, hj0⟩
  have hcardC : (C.card : ℂ) = (2 : ℂ) ^ (S.card - 1) := by
    let e : { σ : Fin n → Bool // σ ∈ C } ≃ (↑(S.erase j0) → Bool) :=
      { toFun := fun σ j => σ.1 j.1
        invFun := fun f => ⟨fun j =>
          if h1 : j ∈ S.erase j0 then f ⟨j, h1⟩
          else if j = j0 then a + ∑ k ∈ S.erase j0,
            (if hk : k ∈ S.erase j0 then f ⟨k, hk⟩ else false)
          else false, by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro j hj
            have hne1 : j ∉ S.erase j0 := fun h => hj (Finset.mem_of_mem_erase h)
            have hne2 : j ≠ j0 := fun h => hj (h ▸ hj0)
            simp [hne1, hne2]
          · rw [← Finset.add_sum_erase _ _ hj0]
            have hnot : j0 ∉ S.erase j0 := Finset.notMem_erase j0 S
            simp only [hnot, ↓reduceDIte, ↓reduceIte]
            have hrest : ∑ k ∈ S.erase j0,
                (if h1 : k ∈ S.erase j0 then f ⟨k, h1⟩
                  else if k = j0 then a + ∑ k ∈ S.erase j0,
                    (if hk : k ∈ S.erase j0 then f ⟨k, hk⟩ else false)
                  else false) =
                ∑ k ∈ S.erase j0, (if hk : k ∈ S.erase j0 then f ⟨k, hk⟩ else false) :=
              Finset.sum_congr rfl fun k hk => by simp [hk]
            rw [hrest, add_assoc]
            have hcancel : ∀ x : Bool, x + x = false := Bool.xor_self
            rw [hcancel]
            exact add_zero a⟩
        left_inv := fun ⟨σ, hσ⟩ => by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
          ext j
          by_cases h1 : j ∈ S.erase j0
          · simp [h1]
          · by_cases h2 : j = j0
            · rw [h2]
              have hnot : j0 ∉ S.erase j0 := Finset.notMem_erase j0 S
              simp only [hnot, ↓reduceDIte, ↓reduceIte]
              have hsum : ∑ k ∈ S.erase j0, (if hk : k ∈ S.erase j0 then σ k else false) =
                  ∑ k ∈ S.erase j0, σ k := Finset.sum_congr rfl fun k hk => by simp [hk]
              rw [hsum, ← hσ.2, ← Finset.add_sum_erase _ _ hj0, add_assoc]
              have hcancel : ∀ x : Bool, x + x = false := Bool.xor_self
              rw [hcancel]
              exact Bool.xor_false (σ j0)
            · have hnotS : j ∉ S := fun hS => h1 (Finset.mem_erase.mpr ⟨h2, hS⟩)
              simp [h1, h2, hσ.1 j hnotS]
        right_inv := fun f => by
          ext ⟨j, hj⟩
          simp [hj] }
    have hnat : C.card = 2 ^ (S.card - 1) := by
      have h1 : Fintype.card { σ : Fin n → Bool // σ ∈ C } = Fintype.card (↑(S.erase j0) → Bool) :=
        Fintype.card_congr e
      rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        Finset.card_erase_of_mem hj0] at h1
      exact h1
    rw [hnat]
    norm_cast
  have hT_eval : ∀ T ∈ S.powerset,
      ∑ σ ∈ C, (∏ j ∈ T, (signVal (σ j) : ℂ)) * ((∏ j ∈ T, B j) * ∏ j ∈ S \ T, A j) =
      if T = ∅ then (C.card : ℂ) * (∏ j ∈ S, A j)
      else if T = S then (C.card : ℂ) * ((signVal a : ℂ) * ∏ j ∈ S, B j)
      else 0 := by
    intro T hT
    rw [← Finset.sum_mul]
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
    by_cases hTe : T = ∅
    · subst hTe
      simp [Finset.sdiff_empty]
    · by_cases hTS : T = S
      · rw [hTS]
        have hne : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨j0, hj0⟩
        rw [ite_eq_right_iff.mpr (fun h => (hne h).elim),
          ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
        have hconst : ∀ σ ∈ C, ∏ j ∈ S, (signVal (σ j) : ℂ) = (signVal a : ℂ) := by
          intro σ hσ
          have hσa : ∑ j ∈ S, σ j = a := (Finset.mem_filter.mp hσ).2.2
          have hprod_sum : ∀ U : Finset (Fin n),
              ∏ j ∈ U, (signVal (σ j) : ℂ) = (signVal (∑ j ∈ U, σ j) : ℂ) := by
            intro U
            induction U using Finset.induction_on with
            | empty =>
              change 1 = (signVal false : ℂ)
              simp [signVal_false]
            | @insert u U hu ih =>
              rw [Finset.prod_insert hu, Finset.sum_insert hu, Bool.add_eq_xor, signVal_xor]
              push_cast
              rw [ih]
          rw [hprod_sum S, hσa]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Finset.sdiff_self,
          Finset.prod_empty, mul_one]
        ring
      · rw [ite_eq_right_iff.mpr (fun h => (hTe h).elim),
          ite_eq_right_iff.mpr (fun h => (hTS h).elim)]
        have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
        have hSdiff_ne : (S \ T).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          exact hTS (Finset.Subset.antisymm hTsub hempty)
        rcases hTne with ⟨j1, hj1⟩
        rcases hSdiff_ne with ⟨j2, hj2⟩
        have hj1S : j1 ∈ S := hTsub hj1
        have hj2S : j2 ∈ S := (Finset.mem_sdiff.mp hj2).1
        have hj2notT : j2 ∉ T := (Finset.mem_sdiff.mp hj2).2
        have hj12 : j1 ≠ j2 := fun h => hj2notT (h ▸ hj1)
        let flip : (Fin n → Bool) → (Fin n → Bool) := fun σ j =>
          if j = j1 ∨ j = j2 then !(σ j) else σ j
        have hflip_invol : ∀ σ, flip (flip σ) = σ := by
          intro σ; ext j; by_cases h : j = j1 ∨ j = j2 <;> simp [flip, h]
        have hflip_mem : ∀ σ ∈ C, flip σ ∈ C := by
          intro σ hσ
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          constructor
          · intro j hj
            have hne1 : j ≠ j1 := fun h => hj (h ▸ hj1S)
            have hne2 : j ≠ j2 := fun h => hj (h ▸ hj2S)
            simp [flip, hne1, hne2, hσ.1 j hj]
          · have hsum_flip : ∑ j ∈ S, flip σ j = ∑ j ∈ S, σ j := by
              rw [← Finset.add_sum_erase _ _ hj1S, ← Finset.add_sum_erase _ _ hj1S]
              have hj2' : j2 ∈ S.erase j1 := Finset.mem_erase.mpr ⟨hj12.symm, hj2S⟩
              rw [← Finset.add_sum_erase _ _ hj2', ← Finset.add_sum_erase _ _ hj2']
              have hrest : ∑ j ∈ (S.erase j1).erase j2, flip σ j =
                  ∑ j ∈ (S.erase j1).erase j2, σ j :=
                Finset.sum_congr rfl fun j hj => by
                  have hne2 : j ≠ j2 := (Finset.mem_erase.mp hj).1
                  have hne1 : j ≠ j1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
                  simp [flip, hne1, hne2]
              rw [hrest]
              simp only [flip, true_or, or_true, ↓reduceIte]
              have hpair_xor : ∀ b1 b2 : Bool, (!b1) + (!b2) = b1 + b2 := by decide
              rw [← add_assoc, ← add_assoc, hpair_xor]
            rw [hsum_flip, hσ.2]
        have hflip_neg : ∀ σ, ∏ j ∈ T, (signVal (flip σ j) : ℂ) =
            -(∏ j ∈ T, (signVal (σ j) : ℂ)) := by
          intro σ
          rw [← Finset.mul_prod_erase _ _ hj1, ← Finset.mul_prod_erase _ _ hj1]
          have h1 : (signVal (flip σ j1) : ℂ) = -(signVal (σ j1) : ℂ) := by
            simp [flip, signVal_not]
          have hrest : ∏ j ∈ T.erase j1, (signVal (flip σ j) : ℂ) =
              ∏ j ∈ T.erase j1, (signVal (σ j) : ℂ) :=
            Finset.prod_congr rfl fun j hj => by
              have hne1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
              have hne2 : j ≠ j2 := fun h => hj2notT (h ▸ Finset.mem_of_mem_erase hj)
              simp [flip, hne1, hne2]
          rw [h1, hrest, neg_mul]
        have hzero : ∑ σ ∈ C, ∏ j ∈ T, (signVal (σ j) : ℂ) = 0 := by
          have hbij : ∑ σ ∈ C, ∏ j ∈ T, (signVal (flip σ j) : ℂ) =
              ∑ σ ∈ C, ∏ j ∈ T, (signVal (σ j) : ℂ) :=
            Finset.sum_nbij flip hflip_mem
              (fun σ1 _ σ2 _ h => by
                have := congrArg flip h; rwa [hflip_invol, hflip_invol] at this)
              (fun σ hσ => ⟨flip σ, hflip_mem σ hσ, hflip_invol σ⟩)
              (fun _ _ => rfl)
          simp_rw [hflip_neg, Finset.sum_neg_distrib] at hbij
          have h2 : (2 : ℂ) * ∑ σ ∈ C, ∏ j ∈ T, (signVal (σ j) : ℂ) = 0 := by
            linear_combination -hbij
          exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
        rw [hzero, zero_mul]
  rw [Finset.sum_congr rfl hT_eval]
  have hS_ne_empty : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨j0, hj0⟩
  have hmem_empty : ∅ ∈ S.powerset := Finset.empty_mem_powerset S
  have hmem_S : S ∈ S.powerset := Finset.mem_powerset_self S
  rw [← Finset.add_sum_erase _ _ hmem_empty]
  have hmem_S' : S ∈ S.powerset.erase ∅ := Finset.mem_erase.mpr ⟨hS_ne_empty, hmem_S⟩
  rw [← Finset.add_sum_erase _ _ hmem_S']
  have hrest_zero : ∑ T ∈ (S.powerset.erase ∅).erase S,
      (if T = ∅ then (C.card : ℂ) * ∏ j ∈ S, A j
        else if T = S then (C.card : ℂ) * ((signVal a : ℂ) * ∏ j ∈ S, B j)
        else 0) = 0 :=
    Finset.sum_eq_zero fun T hT => by
      have hneS : T ≠ S := (Finset.mem_erase.mp hT).1
      have hneE : T ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hT)).1
      simp [hneE, hneS]
  rw [hrest_zero, add_zero]
  simp only [↓reduceIte, hS_ne_empty, hcardC]
  ring

/-- **Section 4.1 encryption factorization**: sampling single-qubit Pauli eigenvalue signs
uniformly subject to `∏_{j ∈ S} σ_j = (-1)^a`, preparing the corresponding single-qubit Pauli
eigenstates on `S` and `I/2` outside `S`, yields the exact Construction 1 ciphertext state
`ρ_{θ, a} = 2^{-n}(I + (-1)^a P_θ)`. -/
theorem pauliEncState_eq_singleQubitMixture {n : ℕ} (θ : NonIdPauliLabel n) (a : Bool) :
    ((2 : ℂ) ^ ((pauliSupport θ.1).card - 1))⁻¹ •
      ∑ σ ∈ paritySignConfigs θ.1 a, singleQubitProductState θ.1 σ =
    (pauliReflectionEnsemble n).encState θ a := by
  have hS : (pauliSupport θ.1).Nonempty := pauliSupport_nonempty θ
  ext y y'
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, singleQubitProductState,
    Matrix.of_apply, ReflectionEnsemble.encState, Matrix.add_apply, pauliReflectionEnsemble]
  have hsplit_prod : ∀ σ : Fin n → Bool,
      (∏ j : Fin n,
        if j ∈ pauliSupport θ.1 then
          singleQubitEigenProj (θ.1.1 j) (θ.1.2 j) (σ j) (y j) (y' j)
        else (2 : ℂ)⁻¹ * (1 : Matrix Bool Bool ℂ) (y j) (y' j)) =
      (∏ j ∈ (pauliSupport θ.1)ᶜ, (2 : ℂ)⁻¹ * (1 : Matrix Bool Bool ℂ) (y j) (y' j)) *
        ((2 : ℂ)⁻¹ ^ (pauliSupport θ.1).card *
          ∏ j ∈ pauliSupport θ.1, ((1 : Matrix Bool Bool ℂ) (y j) (y' j) +
            (signVal (σ j) : ℂ) * singleQubitPauli (θ.1.1 j) (θ.1.2 j) (y j) (y' j))) := by
    intro σ
    rw [← Finset.prod_mul_prod_compl (pauliSupport θ.1)]
    have h1 : ∏ j ∈ pauliSupport θ.1,
        (if j ∈ pauliSupport θ.1 then
          singleQubitEigenProj (θ.1.1 j) (θ.1.2 j) (σ j) (y j) (y' j)
        else (2 : ℂ)⁻¹ * (1 : Matrix Bool Bool ℂ) (y j) (y' j)) =
        (2 : ℂ)⁻¹ ^ (pauliSupport θ.1).card *
          ∏ j ∈ pauliSupport θ.1, ((1 : Matrix Bool Bool ℂ) (y j) (y' j) +
            (signVal (σ j) : ℂ) * singleQubitPauli (θ.1.1 j) (θ.1.2 j) (y j) (y' j)) := by
      have hcongr : ∏ j ∈ pauliSupport θ.1,
          (if j ∈ pauliSupport θ.1 then
            singleQubitEigenProj (θ.1.1 j) (θ.1.2 j) (σ j) (y j) (y' j)
          else (2 : ℂ)⁻¹ * (1 : Matrix Bool Bool ℂ) (y j) (y' j)) =
          ∏ j ∈ pauliSupport θ.1, ((2 : ℂ)⁻¹ * ((1 : Matrix Bool Bool ℂ) (y j) (y' j) +
            (signVal (σ j) : ℂ) * singleQubitPauli (θ.1.1 j) (θ.1.2 j) (y j) (y' j))) :=
        Finset.prod_congr rfl fun j hj => by
          rw [ite_eq_left_iff.mpr (fun h => (h hj).elim)]
          simp only [singleQubitEigenProj, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const]
    have h2 : ∏ j ∈ (pauliSupport θ.1)ᶜ,
        (if j ∈ pauliSupport θ.1 then
          singleQubitEigenProj (θ.1.1 j) (θ.1.2 j) (σ j) (y j) (y' j)
        else (2 : ℂ)⁻¹ * (1 : Matrix Bool Bool ℂ) (y j) (y' j)) =
        ∏ j ∈ (pauliSupport θ.1)ᶜ, (2 : ℂ)⁻¹ * (1 : Matrix Bool Bool ℂ) (y j) (y' j) :=
      Finset.prod_congr rfl fun j hj => by
        rw [ite_eq_right_iff.mpr (fun h => (Finset.mem_compl.mp hj h).elim)]
    rw [h1, h2, mul_comm]
  simp_rw [hsplit_prod, ← Finset.mul_sum]
  rw [paritySignConfigs, sum_parity_prod_add_sign (pauliSupport θ.1) hS a]
  have hout : ∏ j ∈ (pauliSupport θ.1)ᶜ, (2 : ℂ)⁻¹ * (1 : Matrix Bool Bool ℂ) (y j) (y' j) =
      (2 : ℂ)⁻¹ ^ (pauliSupport θ.1)ᶜ.card *
        ∏ j ∈ (pauliSupport θ.1)ᶜ, (1 : Matrix Bool Bool ℂ) (y j) (y' j) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [hout]
  have hout_pauli : ∏ j ∈ (pauliSupport θ.1)ᶜ, (1 : Matrix Bool Bool ℂ) (y j) (y' j) =
      ∏ j ∈ (pauliSupport θ.1)ᶜ, singleQubitPauli (θ.1.1 j) (θ.1.2 j) (y j) (y' j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hnot : j ∉ pauliSupport θ.1 := Finset.mem_compl.mp hj
    simp only [pauliSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
    cases hx : θ.1.1 j
    · cases hz : θ.1.2 j
      · rw [singleQubitPauli_false_false]
      · exact (hnot.2 hz).elim
    · exact (hnot.1 hx).elim
  have hprod_one : (∏ j ∈ (pauliSupport θ.1)ᶜ, (1 : Matrix Bool Bool ℂ) (y j) (y' j)) *
      (∏ j ∈ pauliSupport θ.1, (1 : Matrix Bool Bool ℂ) (y j) (y' j)) =
      if y = y' then (1 : ℂ) else 0 := by
    rw [mul_comm, Finset.prod_mul_prod_compl]
    by_cases hy : y = y'
    · subst hy; simp
    · rw [ite_eq_right_iff.mpr (fun h => (hy h).elim)]
      have hex : ∃ j : Fin n, y j ≠ y' j := by
        by_contra hall; push Not at hall; exact hy (funext hall)
      rcases hex with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hprod_pauli : (∏ j ∈ (pauliSupport θ.1)ᶜ, (1 : Matrix Bool Bool ℂ) (y j) (y' j)) *
      (∏ j ∈ pauliSupport θ.1, singleQubitPauli (θ.1.1 j) (θ.1.2 j) (y j) (y' j)) =
      pauliOp θ.1 y y' := by
    rw [hout_pauli, mul_comm, Finset.prod_mul_prod_compl, pauliOp_apply_eq_prod]
  have hpow : ((2 : ℂ) ^ ((pauliSupport θ.1).card - 1))⁻¹ *
      ((2 : ℂ)⁻¹ ^ (pauliSupport θ.1)ᶜ.card * ((2 : ℂ)⁻¹ ^ (pauliSupport θ.1).card *
        (2 : ℂ) ^ ((pauliSupport θ.1).card - 1))) = (Fintype.card (Fin n → Bool) : ℂ)⁻¹ := by
    have hcard_sum : (pauliSupport θ.1)ᶜ.card + (pauliSupport θ.1).card = n := by
      have := Finset.card_add_card_compl (pauliSupport θ.1)
      rw [Fintype.card_fin] at this
      omega
    have hcard_fn : (Fintype.card (Fin n → Bool) : ℂ) = (2 : ℂ) ^ n := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_cast
    rw [hcard_fn, ← inv_pow, ← inv_pow]
    calc (2 : ℂ)⁻¹ ^ ((pauliSupport θ.1).card - 1) *
          ((2 : ℂ)⁻¹ ^ (pauliSupport θ.1)ᶜ.card *
            ((2 : ℂ)⁻¹ ^ (pauliSupport θ.1).card * (2 : ℂ) ^ ((pauliSupport θ.1).card - 1)))
        = ((2 : ℂ)⁻¹ ^ ((pauliSupport θ.1).card - 1) * (2 : ℂ) ^ ((pauliSupport θ.1).card - 1)) *
          ((2 : ℂ)⁻¹ ^ (pauliSupport θ.1)ᶜ.card * (2 : ℂ)⁻¹ ^ (pauliSupport θ.1).card) := by ring
      _ = 1 * (2 : ℂ)⁻¹ ^ ((pauliSupport θ.1)ᶜ.card + (pauliSupport θ.1).card) := by
          rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, ← pow_add]
      _ = (2 : ℂ)⁻¹ ^ n := by rw [one_mul, hcard_sum]
  calc ((2 : ℂ) ^ ((pauliSupport θ.1).card - 1))⁻¹ *
        ((2 : ℂ)⁻¹ ^ (pauliSupport θ.1)ᶜ.card *
          (∏ j ∈ (pauliSupport θ.1)ᶜ, (1 : Matrix Bool Bool ℂ) (y j) (y' j)) *
          ((2 : ℂ)⁻¹ ^ (pauliSupport θ.1).card *
            ((2 : ℂ) ^ ((pauliSupport θ.1).card - 1) *
              (∏ j ∈ pauliSupport θ.1, (1 : Matrix Bool Bool ℂ) (y j) (y' j) +
                (signVal a : ℂ) *
                  ∏ j ∈ pauliSupport θ.1, singleQubitPauli (θ.1.1 j) (θ.1.2 j) (y j) (y' j)))))
      = (((2 : ℂ) ^ ((pauliSupport θ.1).card - 1))⁻¹ *
          ((2 : ℂ)⁻¹ ^ (pauliSupport θ.1)ᶜ.card * ((2 : ℂ)⁻¹ ^ (pauliSupport θ.1).card *
            (2 : ℂ) ^ ((pauliSupport θ.1).card - 1)))) *
        ((∏ j ∈ (pauliSupport θ.1)ᶜ, (1 : Matrix Bool Bool ℂ) (y j) (y' j)) *
            (∏ j ∈ pauliSupport θ.1, (1 : Matrix Bool Bool ℂ) (y j) (y' j)) +
          (signVal a : ℂ) *
            ((∏ j ∈ (pauliSupport θ.1)ᶜ, (1 : Matrix Bool Bool ℂ) (y j) (y' j)) *
              (∏ j ∈ pauliSupport θ.1, singleQubitPauli (θ.1.1 j) (θ.1.2 j) (y j) (y' j)))) := by
          ring
    _ = (Fintype.card (Fin n → Bool) : ℂ)⁻¹ *
          ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y y' +
            (signVal a : ℂ) * pauliOp θ.1 y y') := by
        rw [hpow, hprod_one, hprod_pauli, Matrix.one_apply]

/-- Single-qubit product measurement projector on support `S` (and identity outside `S`) for
outcome assignment `σ` (Section 4.1 decryption). -/
noncomputable def singleQubitMeasureProj {n : ℕ} (v : PauliLabel n) (σ : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y y' =>
    ∏ j : Fin n,
      if j ∈ pauliSupport v then singleQubitEigenProj (v.1 j) (v.2 j) (σ j) (y j) (y' j)
      else (1 : Matrix Bool Bool ℂ) (y j) (y' j)

/-- **Section 4.1 decryption factorization**: measuring the single-qubit Pauli on each coordinate
`j ∈ S` and taking the parity of the outcomes produces the exact decryption projector `E_{θ, a}`. -/
theorem pauliDecEffect_eq_singleQubitParitySum {n : ℕ} (θ : NonIdPauliLabel n) (a : Bool) :
    ∑ σ ∈ paritySignConfigs θ.1 a, singleQubitMeasureProj θ.1 σ =
      ((pauliReflectionEnsemble n).decPOVM θ).effect a := by
  have hS : (pauliSupport θ.1).Nonempty := pauliSupport_nonempty θ
  have hrel : ∀ σ : Fin n → Bool,
      singleQubitMeasureProj θ.1 σ =
        ((2 : ℂ) ^ (pauliSupport θ.1)ᶜ.card) • singleQubitProductState θ.1 σ := by
    intro σ
    ext y y'
    simp only [singleQubitMeasureProj, singleQubitProductState, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    rw [← Finset.prod_mul_prod_compl (pauliSupport θ.1),
      ← Finset.prod_mul_prod_compl (pauliSupport θ.1)]
    have h1 : ∏ j ∈ pauliSupport θ.1,
        (if j ∈ pauliSupport θ.1 then
          singleQubitEigenProj (θ.1.1 j) (θ.1.2 j) (σ j) (y j) (y' j)
        else (1 : Matrix Bool Bool ℂ) (y j) (y' j)) =
        ∏ j ∈ pauliSupport θ.1,
          (if j ∈ pauliSupport θ.1 then
            singleQubitEigenProj (θ.1.1 j) (θ.1.2 j) (σ j) (y j) (y' j)
          else (2 : ℂ)⁻¹ * (1 : Matrix Bool Bool ℂ) (y j) (y' j)) :=
      Finset.prod_congr rfl fun j hj => by
        rw [ite_eq_left_iff.mpr (fun h => (h hj).elim),
          ite_eq_left_iff.mpr (fun h => (h hj).elim)]
    have h2 : ∏ j ∈ (pauliSupport θ.1)ᶜ,
        (if j ∈ pauliSupport θ.1 then
          singleQubitEigenProj (θ.1.1 j) (θ.1.2 j) (σ j) (y j) (y' j)
        else (2 : ℂ)⁻¹ * (1 : Matrix Bool Bool ℂ) (y j) (y' j)) =
        (2 : ℂ)⁻¹ ^ (pauliSupport θ.1)ᶜ.card *
          ∏ j ∈ (pauliSupport θ.1)ᶜ,
            (if j ∈ pauliSupport θ.1 then
              singleQubitEigenProj (θ.1.1 j) (θ.1.2 j) (σ j) (y j) (y' j)
            else (1 : Matrix Bool Bool ℂ) (y j) (y' j)) := by
      have hc : ∀ j ∈ (pauliSupport θ.1)ᶜ,
          (if j ∈ pauliSupport θ.1 then
            singleQubitEigenProj (θ.1.1 j) (θ.1.2 j) (σ j) (y j) (y' j)
          else (2 : ℂ)⁻¹ * (1 : Matrix Bool Bool ℂ) (y j) (y' j)) =
          (2 : ℂ)⁻¹ *
            (if j ∈ pauliSupport θ.1 then
              singleQubitEigenProj (θ.1.1 j) (θ.1.2 j) (σ j) (y j) (y' j)
            else (1 : Matrix Bool Bool ℂ) (y j) (y' j)) := fun j hj => by
          rw [ite_eq_right_iff.mpr (fun h => (Finset.mem_compl.mp hj h).elim),
            ite_eq_right_iff.mpr (fun h => (Finset.mem_compl.mp hj h).elim)]
      rw [Finset.prod_congr rfl hc, Finset.prod_mul_distrib, Finset.prod_const]
    rw [h1, h2]
    have hcancel :
        (2 : ℂ) ^ (pauliSupport θ.1)ᶜ.card * (2 : ℂ)⁻¹ ^ (pauliSupport θ.1)ᶜ.card = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination
      (∏ j ∈ pauliSupport θ.1,
        if j ∈ pauliSupport θ.1 then
          singleQubitEigenProj (θ.1.1 j) (θ.1.2 j) (σ j) (y j) (y' j)
        else (2 : ℂ)⁻¹ * (1 : Matrix Bool Bool ℂ) (y j) (y' j)) *
      (∏ j ∈ (pauliSupport θ.1)ᶜ,
        if j ∈ pauliSupport θ.1 then
          singleQubitEigenProj (θ.1.1 j) (θ.1.2 j) (σ j) (y j) (y' j)
        else (1 : Matrix Bool Bool ℂ) (y j) (y' j)) * (-hcancel)
  simp_rw [hrel, ← Finset.smul_sum]
  have hmix := pauliEncState_eq_singleQubitMixture θ a
  have hsum : ∑ σ ∈ paritySignConfigs θ.1 a, singleQubitProductState θ.1 σ =
      ((2 : ℂ) ^ ((pauliSupport θ.1).card - 1)) • (pauliReflectionEnsemble n).encState θ a := by
    rw [← hmix, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), one_smul]
  rw [hsum, smul_smul, ReflectionEnsemble.decPOVM_effect,
    ReflectionEnsemble.encState_eq_smul_eigenProj, smul_smul]
  have hcard_fn : (Fintype.card (Fin n → Bool) : ℂ) = (2 : ℂ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_cast
  have hSpos : 1 ≤ (pauliSupport θ.1).card := Finset.one_le_card.mpr hS
  have hcard_sum : (pauliSupport θ.1)ᶜ.card + ((pauliSupport θ.1).card - 1) + 1 = n := by
    have := Finset.card_add_card_compl (pauliSupport θ.1)
    rw [Fintype.card_fin] at this
    omega
  rw [hcard_fn]
  have hcoeff : (2 : ℂ) ^ (pauliSupport θ.1)ᶜ.card * (2 : ℂ) ^ ((pauliSupport θ.1).card - 1) *
      (2 / (2 : ℂ) ^ n) = 1 := by
    have h2n : (2 : ℂ) ^ (pauliSupport θ.1)ᶜ.card *
        (2 : ℂ) ^ ((pauliSupport θ.1).card - 1) * 2 = (2 : ℂ) ^ n := by
      rw [← pow_add, ← pow_succ, hcard_sum]
    rw [mul_div_assoc', h2n, div_self (pow_ne_zero _ (by norm_num))]
  rw [hcoeff, one_smul]

end SingleQubitFactorization

end Papers.arxiv_2607_21811
