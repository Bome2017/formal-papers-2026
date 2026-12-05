module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Claudon, Alexis Lucas, Jean-Philip
   Piquemal, César Feniou, Julien Zylberman, "Logarithmic-depth quantum state preparation of
   polynomials", arXiv:2603.16527, https://arxiv.org/abs/2603.16527. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.InnerProductSpace.PartialIsometry
public import Papers.arxiv_2603_16527.CircuitDepth
public import Papers.arxiv_2603_16527.LinearOperator
public import Papers.arxiv_2603_16527.ClassicalCircuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projected Unitary Encodings and the Unary Selection Operator

This module formalizes Appendix A Definition 1 (PUE and SPUE) and Appendix B.3–B.4
(selection operator `S_n`, logarithmic-depth fan-out tree implementation, and Proposition
`prop:spue_1m2pLn`) of `arXiv:2603.16527`:

* `matrixToCLM`, `LayeredCircuit.toCLM`: continuous linear operators on `Qubits n`.
* `IsPUE`, `IsSPUE`, `IsIsoSPUE`: projected unitary encodings and symmetric projected unitary
  encodings using `ContinuousLinearMap.IsPartialIsometry` from `TauCeti`.
* `stateProjIso`, `zeroKet`, `isIsoSPUE_conj_prep`: ancilla state-projection isometries.
* `exists_fanoutTree`: logarithmic-depth CNOT fan-out tree.
* `selectOp`, `prop_selectOp`, `isIsoSPUE_selectOp_flagged`, `prop_spue_1m2pLn`: the unary
  selection operator `S_n` and its SPUE of `1 - 2 p_n L_n`.
-/

open Cslib.Quantum

namespace Papers.arxiv_2603_16527

public section

/-! ### Operator lifting and Projected Unitary Encodings (Appendix A, Definition 1) -/

/-- Lift a matrix on `(Fin n → Bool)` to a continuous linear operator on `Qubits n`. -/
noncomputable def matrixToCLM {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Qubits n →L[ℂ] Qubits n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 (M.mulVec ψ.ofLp)
      map_add' := fun ψ₁ ψ₂ => by ext x; simp [Matrix.mulVec_add]
      map_smul' := fun c ψ => by ext x; simp [Matrix.mulVec_smul] }

/-- Entrywise application of `matrixToCLM`. -/
theorem matrixToCLM_apply {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (ψ : Qubits n) (y : Fin n → Bool) :
    (matrixToCLM M ψ).ofLp y = ∑ x : Fin n → Bool, M y x * ψ.ofLp x := by
  rfl

/-- Applying `matrixToCLM M` to `|x⟩` reads column `x` of `M`. -/
theorem matrixToCLM_ket_apply {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x y : Fin n → Bool) :
    (matrixToCLM M (ket x)).ofLp y = M y x := by
  rw [matrixToCLM_apply, Finset.sum_eq_single x]
  · simp [ket_apply]
  · intro z _ hzx; simp [ket_apply, hzx]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- `matrixToCLM` preserves the identity. -/
@[simp] theorem matrixToCLM_one (n : ℕ) :
    matrixToCLM (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
  ext ψ y
  rw [matrixToCLM_apply]
  simp [Matrix.one_apply]

/-- `matrixToCLM` preserves addition. -/
theorem matrixToCLM_add {n : ℕ} (M N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    matrixToCLM (M + N) = matrixToCLM M + matrixToCLM N := by
  ext ψ y
  simp [matrixToCLM_apply, add_mul, Finset.sum_add_distrib]

/-- `matrixToCLM` preserves subtraction. -/
theorem matrixToCLM_sub {n : ℕ} (M N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    matrixToCLM (M - N) = matrixToCLM M - matrixToCLM N := by
  ext ψ y
  simp [matrixToCLM_apply, sub_mul, Finset.sum_sub_distrib]

/-- `matrixToCLM` preserves scalar multiplication. -/
theorem matrixToCLM_smul {n : ℕ} (c : ℂ) (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    matrixToCLM (c • M) = c • matrixToCLM M := by
  ext ψ y
  simp [matrixToCLM_apply, Finset.mul_sum, mul_assoc]

/-- `matrixToCLM` preserves multiplication. -/
theorem matrixToCLM_mul {n : ℕ} (M N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    matrixToCLM (M * N) = matrixToCLM M ∘L matrixToCLM N := by
  ext ψ y
  simp only [ContinuousLinearMap.comp_apply, matrixToCLM_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- Adjoint of `matrixToCLM M` is `matrixToCLM M.conjTranspose`. -/
theorem matrixToCLM_adjoint {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ContinuousLinearMap.adjoint (matrixToCLM M) = matrixToCLM M.conjTranspose := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro ψ φ
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, matrixToCLM_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- `matrixToCLM` on a diagonal matrix scales each ket `|x⟩` by `d x`. -/
theorem matrixToCLM_diagonal_ket {n : ℕ} (d : (Fin n → Bool) → ℂ) (x : Fin n → Bool) :
    matrixToCLM (Matrix.diagonal d) (ket x) = d x • ket x := by
  ext y
  rw [matrixToCLM_ket_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, Matrix.diagonal_apply]
  by_cases h : y = x <;> simp [h]

/-- Two `ContinuousLinearMap`s on `Qubits n` agree if they agree on all computational basis kets. -/
theorem clm_ext_ket {n : ℕ} {A B : Qubits n →L[ℂ] Qubits n}
    (h : ∀ x : Fin n → Bool, A (ket x) = B (ket x)) : A = B := by
  apply ContinuousLinearMap.ext
  intro ψ
  have hsum : ∑ x : Fin n → Bool, ψ.ofLp x • ket x = ψ := sum_smul_ket ψ
  rw [← hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, map_smul, h x]

/-- Two `ContinuousLinearMap`s on `Qubits n` agree if all matrix elements `⟨y | A | x⟩` agree. -/
theorem clm_ext_inner_ket {n : ℕ} {A B : Qubits n →L[ℂ] Qubits n}
    (h : ∀ y x : Fin n → Bool,
      inner ℂ (ket y) (A (ket x)) = inner ℂ (ket y) (B (ket x))) :
    A = B := by
  apply clm_ext_ket
  intro x
  ext y
  have hy := h y x
  have hL : inner ℂ (ket y) (A (ket x)) = (A (ket x)).ofLp y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single y]
    · simp [ket_apply]
    · intro z _ hzy; simp [ket_apply, hzy]
    · intro hm; exact (hm (Finset.mem_univ y)).elim
  have hR : inner ℂ (ket y) (B (ket x)) = (B (ket x)).ofLp y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single y]
    · simp [ket_apply]
    · intro z _ hzy; simp [ket_apply, hzy]
    · intro hm; exact (hm (Finset.mem_univ y)).elim
  rw [← hL, ← hR, hy]

/-- Continuous linear unitary operator realized by a `LayeredCircuit n`. -/
noncomputable def LayeredCircuit.toCLM {n : ℕ} (C : LayeredCircuit n) :
    Qubits n →L[ℂ] Qubits n :=
  C.eval.toLinearIsometry.toContinuousLinearMap

/-- Applying `C.toCLM` equals `C.eval`. -/
@[simp] theorem LayeredCircuit.toCLM_apply {n : ℕ} (C : LayeredCircuit n) (ψ : Qubits n) :
    C.toCLM ψ = C.eval ψ := by
  rfl

/-- `C.toCLM` agrees with `matrixToCLM (C.matrix : Matrix _ _ ℂ)`. -/
theorem LayeredCircuit.toCLM_eq_matrixToCLM {n : ℕ} (C : LayeredCircuit n) :
    C.toCLM = matrixToCLM (C.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  apply clm_ext_ket
  intro x
  ext y
  rw [LayeredCircuit.toCLM_apply, LayeredCircuit.eval_ket_apply, matrixToCLM_ket_apply]

/-- Adjoint of `C.toCLM` is `C.adjoint.toCLM`. -/
@[simp] theorem LayeredCircuit.toCLM_adjoint {n : ℕ} (C : LayeredCircuit n) :
    ContinuousLinearMap.adjoint C.toCLM = C.adjoint.toCLM := by
  rw [C.toCLM_eq_matrixToCLM, matrixToCLM_adjoint, C.adjoint.toCLM_eq_matrixToCLM,
    LayeredCircuit.matrix_adjoint]
  rfl

/-- `C.toCLM` is unitary (`C.toCLM ∈ unitary (Qubits n →L[ℂ] Qubits n)`). -/
theorem LayeredCircuit.toCLM_mem_unitary {n : ℕ} (C : LayeredCircuit n) :
    C.toCLM ∈ unitary (Qubits n →L[ℂ] Qubits n) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, LayeredCircuit.toCLM_adjoint]
  constructor
  · change C.adjoint.toCLM ∘L C.toCLM = 1
    ext ψ; simp
  · change C.toCLM ∘L C.adjoint.toCLM = 1
    ext ψ; simp

/-- Sequential composition of circuits corresponds to operator composition. -/
@[simp] theorem LayeredCircuit.toCLM_append {n : ℕ} (C D : LayeredCircuit n) :
    (C.append D).toCLM = D.toCLM ∘L C.toCLM := by
  ext ψ; simp

/-- Any involutive circuit (`C.eval (C.eval |x⟩) = |x⟩`) is Hermitian (`C.toCLM† = C.toCLM`). -/
theorem LayeredCircuit.toCLM_selfAdjoint_of_involutive {n : ℕ} (C : LayeredCircuit n)
    (h : ∀ x : Fin n → Bool, C.eval (C.eval (ket x)) = ket x) :
    ContinuousLinearMap.adjoint C.toCLM = C.toCLM := by
  have hsq : C.toCLM ∘L C.toCLM = 1 := by
    apply clm_ext_ket; intro x; simpa using h x
  have hunit : ContinuousLinearMap.adjoint C.toCLM ∘L C.toCLM = 1 := by
    ext ψ; simp
  calc
    ContinuousLinearMap.adjoint C.toCLM
      = ContinuousLinearMap.adjoint C.toCLM ∘L (C.toCLM ∘L C.toCLM) := by rw [hsq]; rfl
    _ = (ContinuousLinearMap.adjoint C.toCLM ∘L C.toCLM) ∘L C.toCLM := by rfl
    _ = C.toCLM := by rw [hunit]; rfl

/-- Wire remapping preserves Hermiticity (`C† = C`). -/
theorem LayeredCircuit.toCLM_mapWires_adjoint_self {m N : ℕ} (e : Fin m ↪ Fin N)
    (C : LayeredCircuit m) (hC : ContinuousLinearMap.adjoint C.toCLM = C.toCLM) :
    ContinuousLinearMap.adjoint (C.mapWires e).toCLM = (C.mapWires e).toCLM := by
  have hmat : ∀ r c : Fin m → Bool,
      star ((C.matrix : Matrix _ _ ℂ) c r) = (C.matrix : Matrix _ _ ℂ) r c := by
    intro r c
    have h1 := congrArg (fun T : Qubits m →L[ℂ] Qubits m => (T (ket c)).ofLp r) hC
    rw [LayeredCircuit.toCLM_eq_matrixToCLM, matrixToCLM_adjoint, matrixToCLM_ket_apply,
      matrixToCLM_ket_apply, Matrix.conjTranspose_apply] at h1
    exact h1
  rw [(C.mapWires e).toCLM_eq_matrixToCLM, matrixToCLM_adjoint]
  congr 1
  ext r c
  rw [Matrix.conjTranspose_apply, LayeredCircuit.matrix_mapWires, LayeredCircuit.matrix_mapWires]
  have hagree : AgreeOff e c r ↔ AgreeOff e r c :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases ha : AgreeOff e r c
  · rw [ite_eq_left (hagree.mpr ha), ite_eq_left ha, hmat (r ∘ e) (c ∘ e)]
  · rw [ite_eq_right (mt hagree.mp ha), ite_eq_right ha, star_zero]

/-- **Definition 1 (`main.tex` lines 382–384) — Projected Unitary Encoding (PUE)**:
`(U, PiL, PiR)` is a PUE of `A : E →L[ℂ] E` if `U` is unitary, `PiL` and `PiR` are partial
isometries (`ContinuousLinearMap.IsPartialIsometry`), and `PiL† ∘L U ∘L PiR = A`. -/
@[expose] def IsPUE {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (U : F →L[ℂ] F) (PiL PiR : E →L[ℂ] F) (A : E →L[ℂ] E) : Prop :=
  U ∈ unitary (F →L[ℂ] F) ∧ PiL.IsPartialIsometry ∧ PiR.IsPartialIsometry ∧
    ContinuousLinearMap.adjoint PiL ∘L U ∘L PiR = A

/-- **Definition 1 (`main.tex` lines 382–384) — Symmetric Projected Unitary Encoding (SPUE)**:
`(U, Pi)` is a SPUE of `A` if `(U, Pi, Pi)` is a PUE of `A` and `U` is Hermitian (`U† = U`). -/
@[expose] def IsSPUE {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (U : F →L[ℂ] F) (Pi : E →L[ℂ] F) (A : E →L[ℂ] E) : Prop :=
  IsPUE U Pi Pi A ∧ ContinuousLinearMap.adjoint U = U

/-- An **isometric SPUE**: an SPUE `(U, Pi)` whose encoding map `Pi` is an isometry
(`Pi† ∘L Pi = 1`). Every state-projected encoding `Pi = |φ⟩ ⊗ I` with `‖φ‖ = 1` satisfies this. -/
@[expose] def IsIsoSPUE {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (U : F →L[ℂ] F) (Pi : E →L[ℂ] F) (A : E →L[ℂ] E) : Prop :=
  IsSPUE U Pi A ∧ ContinuousLinearMap.adjoint Pi ∘L Pi = 1

/-- State-projected ancilla embedding `|φ⟩ ⊗ I : Qubits n →L[ℂ] Qubits (a + n)`.
Wires `0..a-1` carry ancilla state `φ`, and wires `a..a+n-1` carry the target register. -/
noncomputable def stateProjIso {a n : ℕ} (φ : Qubits a) : Qubits n →L[ℂ] Qubits (a + n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 fun y =>
        φ.ofLp (fun i : Fin a => y (Fin.castAdd n i)) *
          ψ.ofLp (fun j : Fin n => y (Fin.natAdd a j))
      map_add' := fun ψ₁ ψ₂ => by ext y; simp [mul_add]
      map_smul' := fun c ψ => by ext y; simp; ring }

/-- Entrywise amplitude of `stateProjIso φ ψ`. -/
theorem stateProjIso_apply {a n : ℕ} (φ : Qubits a) (ψ : Qubits n) (y : Fin (a + n) → Bool) :
    (stateProjIso φ ψ).ofLp y =
      φ.ofLp (fun i : Fin a => y (Fin.castAdd n i)) *
        ψ.ofLp (fun j : Fin n => y (Fin.natAdd a j)) := by
  rfl

/-- Splitting equivalence `(Fin (a + n) → Bool) ≃ (Fin a → Bool) × (Fin n → Bool)`. -/
@[expose] def splitBitsEquiv (a n : ℕ) :
    (Fin (a + n) → Bool) ≃ (Fin a → Bool) × (Fin n → Bool) where
  toFun y := (fun i => y (Fin.castAdd n i), fun j => y (Fin.natAdd a j))
  invFun p := Fin.append p.1 p.2
  left_inv y := by
    ext q
    dsimp only
    by_cases h : q.val < a
    · have hq : q = Fin.castAdd n ⟨q.val, h⟩ := Fin.ext rfl
      rw [hq, Fin.append_left]
    · have hq : q = Fin.natAdd a ⟨q.val - a, by omega⟩ := Fin.ext (by simp; omega)
      rw [hq, Fin.append_right]
  right_inv p := by
    ext i
    · exact Fin.append_left p.1 p.2 i
    · exact Fin.append_right p.1 p.2 i

/-- Forward projection of `splitBitsEquiv a n`. -/
theorem splitBitsEquiv_apply (a n : ℕ) (w : Fin (a + n) → Bool) :
    splitBitsEquiv a n w =
      (fun i : Fin a => w (Fin.castAdd n i), fun j : Fin n => w (Fin.natAdd a j)) := by
  rfl

/-- Inverse of `splitBitsEquiv a n` appends the two bitstrings. -/
theorem splitBitsEquiv_symm_apply (a n : ℕ) (p : (Fin a → Bool) × (Fin n → Bool)) :
    (splitBitsEquiv a n).symm p = Fin.append p.1 p.2 := by
  rfl

/-- `stateProjIso` on basis kets yields `ket (Fin.append u x)`. -/
theorem stateProjIso_ket {a n : ℕ} (u : Fin a → Bool) (x : Fin n → Bool) :
    stateProjIso (ket u) (ket x) = ket (Fin.append u x) := by
  ext y
  rw [stateProjIso_apply, ket_apply, ket_apply, ket_apply]
  have hiff : ((fun i : Fin a => y (Fin.castAdd n i)) = u ∧
      (fun j : Fin n => y (Fin.natAdd a j)) = x) ↔ y = Fin.append u x := by
    constructor
    · rintro ⟨hu, hx⟩
      apply (splitBitsEquiv a n).injective
      apply Prod.ext
      · simpa [splitBitsEquiv, Fin.append_left] using hu
      · simpa [splitBitsEquiv, Fin.append_right] using hx
    · rintro rfl
      exact ⟨funext fun i => Fin.append_left u x i, funext fun j => Fin.append_right u x j⟩
  by_cases hy : y = Fin.append u x
  · rcases hiff.mpr hy with ⟨hu, hx⟩
    rw [ite_eq_left hy, ite_eq_left hu, ite_eq_left hx, mul_one]
  · have hnot : ¬((fun i : Fin a => y (Fin.castAdd n i)) = u ∧
        (fun j : Fin n => y (Fin.natAdd a j)) = x) := mt hiff.mp hy
    by_cases hu : (fun i : Fin a => y (Fin.castAdd n i)) = u
    · have hx : (fun j : Fin n => y (Fin.natAdd a j)) ≠ x := fun hx => hnot ⟨hu, hx⟩
      rw [ite_eq_right hy, ite_eq_left hu, ite_eq_right hx, mul_zero]
    · rw [ite_eq_right hy, ite_eq_right hu, zero_mul]

/-- Inner product of `stateProjIso` vectors factors as `⟨φ₁ | φ₂⟩ * ⟨ψ₁ | ψ₂⟩`. -/
theorem inner_stateProjIso {a n : ℕ} (φ₁ φ₂ : Qubits a) (ψ₁ ψ₂ : Qubits n) :
    inner ℂ (stateProjIso φ₁ ψ₁) (stateProjIso φ₂ ψ₂) =
      inner ℂ φ₁ φ₂ * inner ℂ ψ₁ ψ₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, stateProjIso_apply, star_mul']
  rw [Fintype.sum_equiv (splitBitsEquiv a n) _
    (fun p : (Fin a → Bool) × (Fin n → Bool) =>
      (φ₂.ofLp p.1 * ψ₂.ofLp p.2) * (star (φ₁.ofLp p.1) * star (ψ₁.ofLp p.2)))
    (fun y => by rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- `stateProjIso φ` is an isometry (`(stateProjIso φ)† ∘L stateProjIso φ = 1`) when `‖φ‖ = 1`. -/
theorem adjoint_stateProjIso_comp_self {a n : ℕ} {φ : Qubits a} (hφ : ‖φ‖ = 1) :
    ContinuousLinearMap.adjoint (stateProjIso φ) ∘L stateProjIso (n := n) φ = 1 := by
  apply clm_ext_inner_ket
  intro y x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_stateProjIso, inner_self_eq_norm_sq_to_K, hφ]
  simp

/-- `stateProjIso φ` is a partial isometry when `‖φ‖ = 1`. -/
theorem isPartialIsometry_stateProjIso {a n : ℕ} {φ : Qubits a} (hφ : ‖φ‖ = 1) :
    (stateProjIso (n := n) φ).IsPartialIsometry := by
  rw [ContinuousLinearMap.isPartialIsometry_iff]
  change (stateProjIso φ) ∘L ((ContinuousLinearMap.adjoint (stateProjIso φ)) ∘L
    stateProjIso φ) = stateProjIso φ
  rw [adjoint_stateProjIso_comp_self hφ]
  rfl

/-- Applying a circuit on the ancilla register commutes with `stateProjIso`. -/
theorem mapWires_castAdd_stateProjIso {a n : ℕ} (C : LayeredCircuit a)
    (φ : Qubits a) (ψ : Qubits n) :
    (C.mapWires (Fin.castAddEmb n)).toCLM (stateProjIso φ ψ) = stateProjIso (C.eval φ) ψ := by
  have hket : ∀ (u : Fin a → Bool) (x : Fin n → Bool),
      (C.mapWires (Fin.castAddEmb n)).toCLM (stateProjIso (ket u) (ket x)) =
        stateProjIso (C.eval (ket u)) (ket x) := by
    intro u x
    ext y
    rw [stateProjIso_ket, LayeredCircuit.toCLM_apply, LayeredCircuit.eval_ket_apply,
      LayeredCircuit.matrix_mapWires, stateProjIso_apply, LayeredCircuit.eval_ket_apply, ket_apply]
    have hcomp_y : y ∘ Fin.castAddEmb n = fun i : Fin a => y (Fin.castAdd n i) := rfl
    have hcomp_u : Fin.append u x ∘ Fin.castAddEmb n = u := by
      ext i; exact Fin.append_left u x i
    have hagree : AgreeOff (Fin.castAddEmb n) y (Fin.append u x) ↔
        (fun j : Fin n => y (Fin.natAdd a j)) = x := by
      constructor
      · intro ha; ext j
        have := ha (Fin.natAdd a j) (fun i hi => by
          have := congrArg Fin.val hi; simp at this; omega)
        simpa [Fin.append_right] using this
      · intro hx q hq
        have hqa : a ≤ q.val := by
          by_contra hlt; push Not at hlt
          exact hq ⟨q.val, hlt⟩ (Fin.ext rfl)
        have hqeq : q = Fin.natAdd a ⟨q.val - a, by omega⟩ := Fin.ext (by simp; omega)
        rw [hqeq, Fin.append_right]
        exact congrFun hx ⟨q.val - a, by omega⟩
    rw [hcomp_y, hcomp_u]
    by_cases hx : (fun j : Fin n => y (Fin.natAdd a j)) = x
    · rw [ite_eq_left (hagree.mpr hx), ite_eq_left hx, mul_one]
    · rw [ite_eq_right (mt hagree.mp hx), ite_eq_right hx, mul_zero]
  have hsum_phi : ∀ (f : (Fin a → Bool) → Qubits a) (w : Qubits n),
      stateProjIso (∑ u, f u) w = ∑ u, stateProjIso (f u) w := by
    intro f w; ext y
    rw [stateProjIso_apply, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_mul]
    rfl
  have hsmul_phi : ∀ (c : ℂ) (v : Qubits a) (w : Qubits n),
      stateProjIso (c • v) w = c • stateProjIso v w := by
    intro c v w; ext y; simp [stateProjIso_apply, mul_assoc]
  rw [← sum_smul_ket φ, ← sum_smul_ket ψ]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [hsum_phi, map_sum, hsum_phi]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hsmul_phi, hsmul_phi, map_smul, hket u x]

/-- Embedding a single 1-qubit gate on wire `q : Fin a` into `a + m` qubits via `Fin.castAddEmb m`
realizes the same operator as placing the gate directly on `Fin.castAdd m q`. -/
theorem toCLM_mapWires_castAdd_single_placed1 {a m : ℕ} (g : Gate 1) (q : Fin a) :
    ((LayeredCircuit.single (placed1 g q) (by simp)).mapWires (Fin.castAddEmb m)).toCLM =
      (LayeredCircuit.single (placed1 g (Fin.castAdd m q)) (by simp)).toCLM := by
  rw [LayeredCircuit.toCLM_eq_matrixToCLM, LayeredCircuit.toCLM_eq_matrixToCLM]
  congr 1; ext y x
  rw [LayeredCircuit.matrix_mapWires, LayeredCircuit.matrix_single, LayeredCircuit.matrix_single,
    placed1_matrix_apply, placed1_matrix_apply]
  have hiff : (AgreeOff (Fin.castAddEmb m) y x ∧
      ∀ j : Fin a, j ≠ q → (y ∘ Fin.castAddEmb m) j = (x ∘ Fin.castAddEmb m) j) ↔
      ∀ j : Fin (a + m), j ≠ Fin.castAdd m q → y j = x j := by
    constructor
    · rintro ⟨hoff, hloc⟩ j hne
      by_cases hja : j.val < a
      · have hj : j = Fin.castAdd m ⟨j.val, hja⟩ := Fin.ext rfl
        have hneq : (⟨j.val, hja⟩ : Fin a) ≠ q := fun heq => hne (by rw [hj, heq])
        have := hloc ⟨j.val, hja⟩ hneq
        rw [hj]; exact this
      · apply hoff j
        intro i hi
        have := congrArg Fin.val hi; simp at this; omega
    · intro hall
      refine ⟨fun j hj => hall j (fun heq => hj q heq.symm), fun j hne => ?_⟩
      apply hall (Fin.castAdd m j)
      intro heq; exact hne (Fin.castAdd_injective a m heq)
  by_cases hc : ∀ j : Fin (a + m), j ≠ Fin.castAdd m q → y j = x j
  · rcases hiff.mpr hc with ⟨hoff, hloc⟩
    rw [ite_eq_left hoff, ite_eq_left hloc, ite_eq_left hc]; rfl
  · rw [ite_eq_right hc]
    by_cases hoff : AgreeOff (Fin.castAddEmb m) y x
    · have hnot : ¬∀ j : Fin a, j ≠ q → (y ∘ Fin.castAddEmb m) j = (x ∘ Fin.castAddEmb m) j :=
        fun hloc => hc (hiff.mp ⟨hoff, hloc⟩)
      rw [ite_eq_left hoff, ite_eq_right hnot]
    · rw [ite_eq_right hoff]

/-- All-zero computational basis state `|0^a⟩` on `a` qubits. -/
noncomputable def zeroKet (a : ℕ) : Qubits a :=
  ket (fun _ : Fin a => false)

/-- `zeroKet a` equals the computational basis ket `ket (fun _ => false)`. -/
theorem zeroKet_eq_ket (a : ℕ) : zeroKet a = ket (fun _ : Fin a => false) := by
  rfl

/-- Transport an existential isometric SPUE across an arithmetic equality of ancilla counts. -/
theorem exists_spue_castAnc {a₁ a₂ n d s : ℕ} (ha : a₁ = a₂) {A : Qubits n →L[ℂ] Qubits n}
    (h : ∃ U : LayeredCircuit (a₁ + n), U.depth ≤ d ∧ U.size ≤ s ∧
      IsIsoSPUE U.toCLM (stateProjIso (zeroKet a₁)) A) :
    ∃ U : LayeredCircuit (a₂ + n), U.depth ≤ d ∧ U.size ≤ s ∧
      IsIsoSPUE U.toCLM (stateProjIso (zeroKet a₂)) A := by
  subst ha; exact h

/-- `‖zeroKet a‖ = 1`. -/
@[simp] theorem norm_zeroKet (a : ℕ) : ‖zeroKet a‖ = 1 :=
  norm_ket _

/-- Conjugating an isometric SPUE `(U, |φ⟩ ⊗ I)` by an ancilla state-preparation circuit `Ψ`
mapping `|0^a⟩ ↦ |φ⟩` yields an isometric SPUE `((Ψ† ⊗ I) U (Ψ ⊗ I), |0^a⟩ ⊗ I)`. -/
theorem isIsoSPUE_conj_prep {a n : ℕ} {U : Qubits (a + n) →L[ℂ] Qubits (a + n)}
    {φ : Qubits a} {A : Qubits n →L[ℂ] Qubits n}
    (hSPUE : IsIsoSPUE U (stateProjIso φ) A)
    (Ψ : LayeredCircuit a) (hΨ : Ψ.eval (zeroKet a) = φ) :
    let V : Qubits (a + n) →L[ℂ] Qubits (a + n) :=
      (Ψ.mapWires (Fin.castAddEmb n)).toCLM
    IsIsoSPUE (ContinuousLinearMap.adjoint V ∘L U ∘L V)
      (stateProjIso (zeroKet a)) A := by
  intro V
  have hV_unit : V ∈ unitary (Qubits (a + n) →L[ℂ] Qubits (a + n)) :=
    LayeredCircuit.toCLM_mem_unitary _
  have hV_star : ContinuousLinearMap.adjoint V ∘L V = 1 := by
    have := (Unitary.mem_iff.mp hV_unit).1
    rwa [ContinuousLinearMap.star_eq_adjoint] at this
  have hV_star' : V ∘L ContinuousLinearMap.adjoint V = 1 := by
    have := (Unitary.mem_iff.mp hV_unit).2
    rwa [ContinuousLinearMap.star_eq_adjoint] at this
  have hV_comp : V ∘L stateProjIso (zeroKet a) = stateProjIso φ := by
    ext ψ
    rw [ContinuousLinearMap.comp_apply, mapWires_castAdd_stateProjIso, hΨ]
  have hV_comp_adj : ContinuousLinearMap.adjoint (stateProjIso (zeroKet a)) ∘L
      ContinuousLinearMap.adjoint V = ContinuousLinearMap.adjoint (stateProjIso φ) := by
    rw [← ContinuousLinearMap.adjoint_comp, hV_comp]
  have hU_unit := hSPUE.1.1.1
  have hU_adj := hSPUE.1.2
  have hU_eq := hSPUE.1.1.2.2.2
  have hW_adj : ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint V ∘L U ∘L V) =
      ContinuousLinearMap.adjoint V ∘L U ∘L V := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, hU_adj]
    rfl
  have hW_unit : ContinuousLinearMap.adjoint V ∘L U ∘L V ∈
      unitary (Qubits (a + n) →L[ℂ] Qubits (a + n)) := by
    have hU_sq : U ∘L U = 1 := by
      have := (Unitary.mem_iff.mp hU_unit).1
      rwa [ContinuousLinearMap.star_eq_adjoint, hU_adj] at this
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, hW_adj]
    have hsq : (ContinuousLinearMap.adjoint V ∘L U ∘L V) ∘L
        (ContinuousLinearMap.adjoint V ∘L U ∘L V) = 1 := by
      calc
        (ContinuousLinearMap.adjoint V ∘L U ∘L V) ∘L
            (ContinuousLinearMap.adjoint V ∘L U ∘L V)
          = ContinuousLinearMap.adjoint V ∘L U ∘L
              (V ∘L ContinuousLinearMap.adjoint V) ∘L U ∘L V := rfl
        _ = ContinuousLinearMap.adjoint V ∘L (U ∘L U) ∘L V := by rw [hV_star']; rfl
        _ = ContinuousLinearMap.adjoint V ∘L V := by rw [hU_sq]; rfl
        _ = 1 := hV_star
    exact ⟨hsq, hsq⟩
  refine ⟨⟨⟨hW_unit, isPartialIsometry_stateProjIso (norm_zeroKet a),
    isPartialIsometry_stateProjIso (norm_zeroKet a), ?_⟩, hW_adj⟩,
    adjoint_stateProjIso_comp_self (norm_zeroKet a)⟩
  calc
    ContinuousLinearMap.adjoint (stateProjIso (zeroKet a)) ∘L
        (ContinuousLinearMap.adjoint V ∘L U ∘L V) ∘L stateProjIso (zeroKet a)
      = (ContinuousLinearMap.adjoint (stateProjIso (zeroKet a)) ∘L
          ContinuousLinearMap.adjoint V) ∘L U ∘L (V ∘L stateProjIso (zeroKet a)) := rfl
    _ = ContinuousLinearMap.adjoint (stateProjIso φ) ∘L U ∘L stateProjIso φ := by
      rw [hV_comp, hV_comp_adj]
    _ = A := hU_eq

/-! ### Logarithmic-depth CNOT fan-out tree -/

/-- Build a single parallel layer of CNOT gates pairing `srcs` with `ts` elementwise. -/
private def cnotPairGates {N : ℕ} :
    (srcs ts : List (Fin N)) → (srcs ++ ts).Nodup → List (ClassicalGate N)
  | [], _, _ => []
  | _, [], _ => []
  | c :: cs, t :: ts, hnd =>
    have hne : c ≠ t := by
      intro h; subst h
      have hmem : c ∈ cs ++ (c :: ts) := List.mem_append_right cs (List.mem_cons_self ..)
      exact (List.nodup_cons.mp hnd).1 hmem
    have hnd' : (cs ++ ts).Nodup := by
      have hsub : (cs ++ ts).Sublist (c :: (cs ++ t :: ts)) :=
        List.Sublist.cons c (List.Sublist.append (List.Sublist.refl cs)
          (List.Sublist.cons t (List.Sublist.refl ts)))
      exact hnd.sublist hsub
    (.cnot c t hne) :: cnotPairGates cs ts hnd'

private theorem cnotPairGates_length {N : ℕ} (srcs ts : List (Fin N))
    (hnd : (srcs ++ ts).Nodup) :
    (cnotPairGates srcs ts hnd).length = min srcs.length ts.length := by
  induction srcs generalizing ts with
  | nil => simp [cnotPairGates]
  | cons c cs ih =>
    cases ts with
    | nil => simp [cnotPairGates]
    | cons t ts => simp [cnotPairGates, ih, Nat.succ_min_succ]

private theorem cnotPairGates_mem_wireSet {N : ℕ} (srcs ts : List (Fin N))
    (hnd : (srcs ++ ts).Nodup) {g : ClassicalGate N} (hg : g ∈ cnotPairGates srcs ts hnd)
    {q : Fin N} (hq : q ∈ g.wireSet) : q ∈ srcs ∨ q ∈ ts := by
  induction srcs generalizing ts with
  | nil => cases hg
  | cons c cs ih =>
    cases ts with
    | nil => cases hg
    | cons t ts =>
      simp only [cnotPairGates, List.mem_cons] at hg
      rcases hg with rfl | hrest
      · rw [ClassicalGate.wireSet_cnot] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_self ..)
      · rcases ih ts _ hrest with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem c h1)
        · exact Or.inr (List.mem_cons_of_mem t h2)

private theorem cnotPairGates_target_mem {N : ℕ} (srcs ts : List (Fin N))
    (hnd : (srcs ++ ts).Nodup) {g : ClassicalGate N} (hg : g ∈ cnotPairGates srcs ts hnd) :
    g.target ∈ ts := by
  induction srcs generalizing ts with
  | nil => cases hg
  | cons c cs ih =>
    cases ts with
    | nil => cases hg
    | cons t ts =>
      simp only [cnotPairGates, List.mem_cons] at hg
      rcases hg with rfl | hrest
      · rw [ClassicalGate.target_cnot]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem t (ih ts _ hrest)

private theorem cnotPairGates_disjoint {N : ℕ} (srcs ts : List (Fin N))
    (hnd : (srcs ++ ts).Nodup) :
    (cnotPairGates srcs ts hnd).Pairwise fun g₁ g₂ => Disjoint g₁.wireSet g₂.wireSet := by
  induction srcs generalizing ts with
  | nil => simp [cnotPairGates]
  | cons c cs ih =>
    cases ts with
    | nil => simp [cnotPairGates]
    | cons t ts =>
      simp only [cnotPairGates, List.pairwise_cons]
      refine ⟨fun g hg => ?_, ih ts _⟩
      rw [ClassicalGate.wireSet_cnot, Finset.disjoint_left]
      intro q hq hqg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have hqmem := cnotPairGates_mem_wireSet cs ts _ hg hqg
      rcases hq with hqc | hqt
      · subst hqc
        have hnot : q ∉ cs ++ t :: ts := (List.nodup_cons.mp hnd).1
        rcases hqmem with h | h
        · exact hnot (List.mem_append_left _ h)
        · exact hnot (List.mem_append_right _ (List.mem_cons_of_mem t h))
      · subst hqt
        have hnd_tail : (cs ++ q :: ts).Nodup := (List.nodup_cons.mp hnd).2
        rw [List.nodup_append] at hnd_tail
        rcases hqmem with h | h
        · exact hnd_tail.2.2 q h q (List.mem_cons_self ..) rfl
        · exact (List.nodup_cons.mp hnd_tail.2.1).1 h

private theorem cnotPairGates_run {N : ℕ} (srcs ts : List (Fin N))
    (hnd : (srcs ++ ts).Nodup) (hlen : ts.length ≤ srcs.length)
    (s : Fin N → Bool) (b : Bool)
    (hsrcs : ∀ q ∈ srcs, s q = b) (hts : ∀ q ∈ ts, s q = false) :
    (⟨cnotPairGates srcs ts hnd, cnotPairGates_disjoint srcs ts hnd⟩ : ClassicalLayer N).run s =
      fun q => if q ∈ ts then b else s q := by
  induction srcs generalizing ts s with
  | nil =>
    cases ts with
    | nil => ext q; simp [cnotPairGates, ClassicalLayer.run_nil]
    | cons t ts => simp at hlen
  | cons c cs ih =>
    cases ts with
    | nil => ext q; simp [cnotPairGates, ClassicalLayer.run_nil]
    | cons t ts =>
      have hlen' : ts.length ≤ cs.length := by simp at hlen; omega
      have hsc : s c = b := hsrcs c (List.mem_cons_self ..)
      have hst : s t = false := hts t (List.mem_cons_self ..)
      have hne_ct : c ≠ t := by
        intro h; subst h
        exact (List.nodup_cons.mp hnd).1 (List.mem_append_right cs (List.mem_cons_self ..))
      have hnd2 : (cs ++ t :: ts).Nodup := (List.nodup_cons.mp hnd).2
      have ht_not_cs : t ∉ cs := by
        rw [List.nodup_append] at hnd2
        intro hm; exact hnd2.2.2 t hm t (List.mem_cons_self ..) rfl
      have ht_not_ts : t ∉ ts := by
        rw [List.nodup_append] at hnd2
        exact (List.nodup_cons.mp hnd2.2.1).1
      have hnd' : (cs ++ ts).Nodup :=
        hnd.sublist (List.Sublist.cons c (List.Sublist.append (List.Sublist.refl cs)
          (List.Sublist.cons t (List.Sublist.refl ts))))
      have hstep :
          (⟨cnotPairGates (c :: cs) (t :: ts) hnd,
            cnotPairGates_disjoint (c :: cs) (t :: ts) hnd⟩ : ClassicalLayer N).run s =
          (⟨cnotPairGates cs ts hnd', cnotPairGates_disjoint cs ts hnd'⟩ : ClassicalLayer N).run
            ((ClassicalGate.cnot c t hne_ct).step s) := by
        have hd_cons : ((ClassicalGate.cnot c t hne_ct) :: cnotPairGates cs ts hnd').Pairwise
            fun g₁ g₂ => Disjoint g₁.wireSet g₂.wireSet :=
          cnotPairGates_disjoint (c :: cs) (t :: ts) hnd
        have h1 : (⟨cnotPairGates (c :: cs) (t :: ts) hnd,
            cnotPairGates_disjoint (c :: cs) (t :: ts) hnd⟩ : ClassicalLayer N).run s =
            (⟨(ClassicalGate.cnot c t hne_ct) :: cnotPairGates cs ts hnd', hd_cons⟩ :
              ClassicalLayer N).run s :=
          ClassicalLayer.run_eq_of_gates_eq rfl s
        rw [h1, ClassicalLayer.run_cons]
      rw [hstep, ClassicalGate.step_cnot, hst, hsc, Bool.false_xor]
      rw [ih ts hnd' hlen' (Function.update s t b)
        (fun q hq => by
          rw [Function.update_of_ne (by intro h; rw [h] at hq; exact ht_not_cs hq)]
          exact hsrcs q (List.mem_cons_of_mem c hq))
        (fun q hq => by
          rw [Function.update_of_ne (by intro h; rw [h] at hq; exact ht_not_ts hq)]
          exact hts q (List.mem_cons_of_mem t hq))]
      ext q
      by_cases hqt : q = t
      · subst hqt; simp [ht_not_ts]
      · simp [hqt]

/-- Logarithmic-depth CNOT fan-out tree from `srcs` (all holding `b`) into `ts` (all `false`),
by induction on the depth budget `d`. -/
private theorem exists_fanoutTree_aux {N : ℕ} :
    ∀ (d : ℕ) (srcs ts : List (Fin N)),
      (srcs ++ ts).Nodup → 1 ≤ srcs.length → ts.length ≤ (2 ^ d - 1) * srcs.length →
      ∃ C : ClassicalCircuit N,
        C.depth ≤ d ∧
        C.size = ts.length ∧
        (∀ A ∈ C.layers, ∀ g ∈ A.gates, ∀ q ∈ g.wireSet, q ∈ srcs ∨ q ∈ ts) ∧
        (∀ A ∈ C.layers, ∀ g ∈ A.gates, g.target ∈ ts) ∧
        ∀ (s : Fin N → Bool) (b : Bool),
          (∀ q ∈ srcs, s q = b) → (∀ q ∈ ts, s q = false) →
          C.run s = fun q => if q ∈ ts then b else s q := by
  intro d
  induction d with
  | zero =>
    intro srcs ts _ _ hlen
    have hts : ts = [] := by
      have : ts.length = 0 := by simpa using hlen
      exact List.eq_nil_of_length_eq_zero this
    subst hts
    refine ⟨ClassicalCircuit.empty N, by simp, by simp,
      fun A hA => by simp only [ClassicalCircuit.layers_empty, List.not_mem_nil] at hA,
      fun A hA => by simp only [ClassicalCircuit.layers_empty, List.not_mem_nil] at hA,
      fun s _ _ _ => by ext q; simp⟩
  | succ d ih =>
    intro srcs ts hnd hsrcs_pos hlen
    by_cases hle : ts.length ≤ srcs.length
    · let L : ClassicalLayer N :=
        ⟨cnotPairGates srcs ts hnd, cnotPairGates_disjoint srcs ts hnd⟩
      refine ⟨ClassicalCircuit.ofLayer L, by simp, ?_, ?_, ?_, ?_⟩
      · simp [L, cnotPairGates_length, Nat.min_eq_right hle]
      · intro A hA g hg q hq
        simp only [ClassicalCircuit.layers_ofLayer, List.mem_singleton] at hA
        subst hA
        exact cnotPairGates_mem_wireSet srcs ts hnd hg hq
      · intro A hA g hg
        simp only [ClassicalCircuit.layers_ofLayer, List.mem_singleton] at hA
        subst hA
        exact cnotPairGates_target_mem srcs ts hnd hg
      · intro s b hs ht
        simpa [ClassicalCircuit.run_ofLayer] using cnotPairGates_run srcs ts hnd hle s b hs ht
    · let ts1 := ts.take srcs.length
      let ts2 := ts.drop srcs.length
      have hts_eq : ts = ts1 ++ ts2 := (List.take_append_drop srcs.length ts).symm
      have hts1_len : ts1.length = srcs.length := by
        simp only [ts1, List.length_take]; omega
      have hts2_len : ts2.length = ts.length - srcs.length := by
        simp [ts2]
      have hnd1 : (srcs ++ ts1).Nodup :=
        hnd.sublist (List.Sublist.append (List.Sublist.refl srcs) (List.take_sublist _ ts))
      have hnd2 : ((srcs ++ ts1) ++ ts2).Nodup := by
        simpa [List.append_assoc, ← hts_eq] using hnd
      have hlen2 : ts2.length ≤ (2 ^ d - 1) * (srcs ++ ts1).length := by
        rw [hts2_len, List.length_append, hts1_len]
        have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have h2d : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        rw [h2d] at hlen
        have hcalc : (2 * 2 ^ d - 1) * srcs.length =
            (2 ^ d - 1) * (srcs.length + srcs.length) + srcs.length := by
          zify [hpow, show 1 ≤ 2 * 2 ^ d by omega]
          ring
        omega
      let L : ClassicalLayer N :=
        ⟨cnotPairGates srcs ts1 hnd1, cnotPairGates_disjoint srcs ts1 hnd1⟩
      rcases ih (srcs ++ ts1) ts2 hnd2 (by simp; omega) hlen2 with
        ⟨C2, hd2, hs2, hw2, ht2, hrun2⟩
      let C := (ClassicalCircuit.ofLayer L).append C2
      refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [C, ClassicalCircuit.depth_append, ClassicalCircuit.depth_ofLayer]; omega
      · simp only [C, ClassicalCircuit.size_append, ClassicalCircuit.size_ofLayer, L,
          cnotPairGates_length, hts1_len, min_self, hs2, hts2_len]; omega
      · intro A hA g hg q hq
        simp only [C, ClassicalCircuit.layers_append, ClassicalCircuit.layers_ofLayer,
          List.mem_append, List.mem_singleton] at hA
        rcases hA with rfl | hAC2
        · rcases cnotPairGates_mem_wireSet srcs ts1 hnd1 hg hq with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_of_mem_take h)
        · rcases hw2 A hAC2 g hg q hq with h | h
          · rcases List.mem_append.mp h with hs' | ht'
            · exact Or.inl hs'
            · exact Or.inr (List.mem_of_mem_take ht')
          · exact Or.inr (List.mem_of_mem_drop h)
      · intro A hA g hg
        simp only [C, ClassicalCircuit.layers_append, ClassicalCircuit.layers_ofLayer,
          List.mem_append, List.mem_singleton] at hA
        rcases hA with rfl | hAC2
        · exact List.mem_of_mem_take (cnotPairGates_target_mem srcs ts1 hnd1 hg)
        · exact List.mem_of_mem_drop (ht2 A hAC2 g hg)
      · intro s b hs ht
        simp only [C, ClassicalCircuit.run_append, ClassicalCircuit.run_ofLayer]
        have hLrun : L.run s = fun q => if q ∈ ts1 then b else s q :=
          cnotPairGates_run srcs ts1 hnd1 (by omega) s b hs
            (fun q hq => ht q (List.mem_of_mem_take hq))
        rw [hLrun]
        have hts12_disj : ∀ q ∈ ts2, q ∉ ts1 := by
          intro q hq2 hq1
          have hnd_ts : (ts1 ++ ts2).Nodup := by
            rw [← hts_eq]; exact hnd.sublist (List.sublist_append_right srcs ts)
          rw [List.nodup_append] at hnd_ts
          exact hnd_ts.2.2 q hq1 q hq2 rfl
        rw [hrun2 _ b
          (fun q hq => by
            rcases List.mem_append.mp hq with h | h
            · by_cases hm : q ∈ ts1 <;> simp [hm, hs q h]
            · simp [h])
          (fun q hq => by
            simp [hts12_disj q hq, ht q (List.mem_of_mem_drop hq)])]
        ext q
        rw [hts_eq]
        by_cases hq2 : q ∈ ts2 <;> by_cases hq1 : q ∈ ts1 <;> simp [hq1, hq2]

/-- Logarithmic-depth CNOT fan-out tree copying `src` into distinct zeroed wires `ts`. -/
theorem exists_fanoutTree {N : ℕ} (src : Fin N) (ts : List (Fin N))
    (hnd : (src :: ts).Nodup) :
    ∃ C : ClassicalCircuit N,
      C.depth ≤ Nat.clog 2 (ts.length + 1) ∧
      C.size = ts.length ∧
      (∀ A ∈ C.layers, ∀ g ∈ A.gates, ∀ q ∈ g.wireSet, q = src ∨ q ∈ ts) ∧
      (∀ A ∈ C.layers, ∀ g ∈ A.gates, g.target ∈ ts) ∧
      ∀ s : Fin N → Bool, (∀ q ∈ ts, s q = false) →
        C.run s = fun q => if q ∈ ts then s src else s q := by
  have hpow : ts.length + 1 ≤ 2 ^ Nat.clog 2 (ts.length + 1) :=
    Nat.le_pow_clog (by decide : 1 < 2) (ts.length + 1)
  have hlen : ts.length ≤ (2 ^ Nat.clog 2 (ts.length + 1) - 1) * ([src]).length := by
    simp; omega
  rcases exists_fanoutTree_aux (Nat.clog 2 (ts.length + 1)) [src] ts hnd (by simp) hlen with
    ⟨C, hd, hs, hw, ht, hrun⟩
  refine ⟨C, hd, hs, ?_, ht, fun s hts => hrun s (s src) (by simp) hts⟩
  intro A hA g hg q hq
  simpa using hw A hA g hg q hq

/-! ### Unary Selection Operator `S_n` (Appendix B.3, Definition & Proposition) -/

/-- Phase factor of the unary selection operator `S_n` on `(ctrl, flag, targ)`. -/
def selectPhase (n : ℕ) (s : Fin ((n + 1) + n) → Bool) : ℂ :=
  if s ⟨n, by omega⟩ then
    ∏ j : Fin n,
      if s ⟨j.val, by omega⟩ && s (Fin.natAdd (n + 1) j) then (-1 : ℂ) else 1
  else 1

/-- Explicit product formula for `selectPhase n s`. -/
theorem selectPhase_apply (n : ℕ) (s : Fin ((n + 1) + n) → Bool) :
    selectPhase n s =
      if s ⟨n, by omega⟩ then
        ∏ j : Fin n,
          if s ⟨j.val, by omega⟩ && s (Fin.natAdd (n + 1) j) then (-1 : ℂ) else 1
      else 1 := by
  rfl

/-- `selectPhase n s * selectPhase n s = 1`. -/
theorem selectPhase_sq (n : ℕ) (s : Fin ((n + 1) + n) → Bool) :
    selectPhase n s * selectPhase n s = 1 := by
  unfold selectPhase
  split_ifs with hf
  · rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j _
    split_ifs <;> ring
  · ring

/-- `star (selectPhase n s) = selectPhase n s`. -/
theorem star_selectPhase (n : ℕ) (s : Fin ((n + 1) + n) → Bool) :
    star (selectPhase n s) = selectPhase n s := by
  unfold selectPhase
  split_ifs with hf
  · rw [star_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · simp

/-- **Definition (`main.tex` lines 851–856) — Selection operator `S_n`**:
Acts on `2n + 1 = (n + 1) + n` qubits (`n` control qubits `0..n-1`, `1` flag qubit `n`,
`n` target qubits `n+1..2n`) as `C(∏_{j=1}^n C_j(Z_j))`. -/
noncomputable def selectOp (n : ℕ) : Qubits ((n + 1) + n) →L[ℂ] Qubits ((n + 1) + n) :=
  matrixToCLM (Matrix.diagonal (selectPhase n))

/-- Action of `selectOp n` on a computational basis ket. -/
theorem selectOp_ket (n : ℕ) (s : Fin ((n + 1) + n) → Bool) :
    selectOp n (ket s) = selectPhase n s • ket s :=
  matrixToCLM_diagonal_ket (selectPhase n) s

/-- `selectOp n` is Hermitian (`S_n† = S_n`). -/
theorem selectOp_adjoint (n : ℕ) :
    ContinuousLinearMap.adjoint (selectOp n) = selectOp n := by
  unfold selectOp
  rw [matrixToCLM_adjoint, Matrix.diagonal_conjTranspose]
  congr 2; funext s; exact star_selectPhase n s

/-- `selectOp n` is unitary (`S_n ∈ unitary`). -/
theorem selectOp_mem_unitary (n : ℕ) :
    selectOp n ∈ unitary (Qubits ((n + 1) + n) →L[ℂ] Qubits ((n + 1) + n)) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, selectOp_adjoint]
  have hsq : selectOp n ∘L selectOp n = 1 := by
    apply clm_ext_ket; intro s
    rw [ContinuousLinearMap.comp_apply, selectOp_ket, map_smul, selectOp_ket, smul_smul,
      selectPhase_sq, one_smul]
    rfl
  exact ⟨hsq, hsq⟩

/-- Parallel layer of `k` `CCZ` gates on mutually disjoint triples `(a i, c i, t i)`. -/
noncomputable def cczLayerAux {N : ℕ} (k : ℕ) (a c t : Fin k → Fin N)
    (hdisj : ∀ i : Fin k, a i ≠ c i ∧ a i ≠ t i ∧ c i ≠ t i)
    (hpair : ∀ i j : Fin k, i ≠ j →
      a i ≠ a j ∧ a i ≠ c j ∧ a i ≠ t j ∧
      c i ≠ a j ∧ c i ≠ c j ∧ c i ≠ t j ∧
      t i ≠ a j ∧ t i ≠ c j ∧ t i ≠ t j) : GateLayer N :=
  ⟨(List.finRange k).map fun i =>
      placedCCZ (a i) (c i) (t i) (hdisj i).1 (hdisj i).2.1 (hdisj i).2.2,
    by
      intro g hg
      rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
      simp,
    by
      rw [List.pairwise_map]
      refine (List.nodup_finRange k).imp fun {i j} hij => ?_
      rw [placedGateDisjoint_iff]
      intro p q
      have h := hpair i j hij
      rcases placedCCZ_wires_mem (a i) (c i) (t i) _ _ _ p with hp | hp | hp <;>
      rcases placedCCZ_wires_mem (a j) (c j) (t j) _ _ _ q with hq | hq | hq <;>
      rw [hp, hq]
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2.1
      · exact h.2.2.2.2.1
      · exact h.2.2.2.2.2.1
      · exact h.2.2.2.2.2.2.1
      · exact h.2.2.2.2.2.2.2.1
      · exact h.2.2.2.2.2.2.2.2⟩

/-- Number of gates in `cczLayerAux` is `k`. -/
@[simp] theorem cczLayerAux_gates_length {N : ℕ} (k : ℕ) (a c t : Fin k → Fin N)
    (hdisj : ∀ i : Fin k, a i ≠ c i ∧ a i ≠ t i ∧ c i ≠ t i)
    (hpair : ∀ i j : Fin k, i ≠ j →
      a i ≠ a j ∧ a i ≠ c j ∧ a i ≠ t j ∧
      c i ≠ a j ∧ c i ≠ c j ∧ c i ≠ t j ∧
      t i ≠ a j ∧ t i ≠ c j ∧ t i ≠ t j) :
    (cczLayerAux k a c t hdisj hpair).gates.length = k := by
  simp [cczLayerAux]

/-- Action of a parallel `CCZ` layer on a computational basis state `|s⟩`. -/
theorem eval_cczLayerAux_ket {N : ℕ} (k : ℕ) (a c t : Fin k → Fin N)
    (hdisj : ∀ i : Fin k, a i ≠ c i ∧ a i ≠ t i ∧ c i ≠ t i)
    (hpair : ∀ i j : Fin k, i ≠ j →
      a i ≠ a j ∧ a i ≠ c j ∧ a i ≠ t j ∧
      c i ≠ a j ∧ c i ≠ c j ∧ c i ≠ t j ∧
      t i ≠ a j ∧ t i ≠ c j ∧ t i ≠ t j)
    (s : Fin N → Bool) :
    (LayeredCircuit.ofLayer (cczLayerAux k a c t hdisj hpair)).eval (ket s) =
      (∏ i : Fin k, if s (a i) && s (c i) && s (t i) then (-1 : ℂ) else 1) • ket s := by
  have hlist : ∀ l : List (Fin k),
      Circuit.eval (l.map fun i =>
        placedCCZ (a i) (c i) (t i) (hdisj i).1 (hdisj i).2.1 (hdisj i).2.2) (ket s) =
        (l.map fun i => if s (a i) && s (c i) && s (t i) then (-1 : ℂ) else 1).prod • ket s := by
    intro l
    induction l with
    | nil => simp [Circuit.eval_nil]
    | cons i l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, Circuit.eval_cons, eval_placedCCZ_ket,
        map_smul, ih, smul_smul]
  rw [LayeredCircuit.eval_eq_circuit_eval, LayeredCircuit.toCircuit_ofLayer]
  exact (hlist (List.finRange k)).trans (by rw [Fin.prod_univ_def])

/-- **Proposition (`main.tex` lines 860–873)**:
The selection operator `S_n` can be implemented in logarithmic depth (`≤ 2 * Nat.clog 2 (n+1) + 1`)
and linear size (`= 3 * n`) using `n` zeroed ancillae (`wires n+1..2n`), realizing a Hermitian
unitary on all `3n + 1 = (2n + 1) + n` qubits. -/
theorem prop_selectOp (n : ℕ) :
    ∃ C : LayeredCircuit ((2 * n + 1) + n),
      C.depth ≤ 2 * Nat.clog 2 (n + 1) + 1 ∧
      C.size = 3 * n ∧
      ContinuousLinearMap.adjoint C.toCLM = C.toCLM ∧
      ∀ s : Fin ((2 * n + 1) + n) → Bool,
        (∀ j : Fin n, s ⟨n + 1 + j.val, by omega⟩ = false) →
        C.eval (ket s) =
          selectPhase n (fun q =>
            if h : q.val < n + 1 then s ⟨q.val, by omega⟩
            else s ⟨2 * n + 1 + (q.val - (n + 1)), by omega⟩) • ket s := by
  let flag : Fin ((2 * n + 1) + n) := ⟨n, by omega⟩
  let ancs : List (Fin ((2 * n + 1) + n)) :=
    (List.finRange n).map fun j => ⟨n + 1 + j.val, by omega⟩
  have hancs_len : ancs.length = n := by simp [ancs]
  have hnd : (flag :: ancs).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hm
      rcases List.mem_map.mp hm with ⟨j, _, hj⟩
      have := congrArg Fin.val hj; simp [flag] at this; omega
    · exact (List.nodup_finRange n).map fun i j hij =>
        Fin.ext (by have := congrArg Fin.val hij; simp at this; omega)
  rcases exists_fanoutTree flag ancs hnd with ⟨F, hFd, hFs, _, _, hFrun⟩
  let a : Fin n → Fin ((2 * n + 1) + n) := fun j => ⟨n + 1 + j.val, by omega⟩
  let c : Fin n → Fin ((2 * n + 1) + n) := fun j => ⟨j.val, by omega⟩
  let t : Fin n → Fin ((2 * n + 1) + n) := fun j => ⟨2 * n + 1 + j.val, by omega⟩
  have hdisj : ∀ j : Fin n, a j ≠ c j ∧ a j ≠ t j ∧ c j ≠ t j := fun j =>
    ⟨fun h => by have := congrArg Fin.val h; dsimp only [a, c] at this; omega,
     fun h => by have := congrArg Fin.val h; dsimp only [a, t] at this; omega,
     fun h => by have := congrArg Fin.val h; dsimp only [c, t] at this; omega⟩
  have hpair : ∀ i j : Fin n, i ≠ j →
      a i ≠ a j ∧ a i ≠ c j ∧ a i ≠ t j ∧
      c i ≠ a j ∧ c i ≠ c j ∧ c i ≠ t j ∧
      t i ≠ a j ∧ t i ≠ c j ∧ t i ≠ t j := fun i j hij => by
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact fun h => by have := congrArg Fin.val h; dsimp only [a, c, t] at this; omega
  let Lccz := LayeredCircuit.ofLayer (cczLayerAux n a c t hdisj hpair)
  let C := (F.toLayeredCircuit.append Lccz).append F.reverse.toLayeredCircuit
  have hLccz_eval : ∀ x : Fin ((2 * n + 1) + n) → Bool,
      Lccz.eval (ket x) =
        (∏ i : Fin n, if x (a i) && x (c i) && x (t i) then (-1 : ℂ) else 1) • ket x :=
    fun x => eval_cczLayerAux_ket n a c t hdisj hpair x
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp only [C, Lccz, LayeredCircuit.depth_append, ClassicalCircuit.depth_toLayeredCircuit,
      LayeredCircuit.depth_ofLayer, ClassicalCircuit.depth_reverse]
    rw [hancs_len] at hFd; omega
  · simp only [C, Lccz, LayeredCircuit.size_append, ClassicalCircuit.size_toLayeredCircuit,
      LayeredCircuit.size_ofLayer, ClassicalCircuit.size_reverse, cczLayerAux_gates_length]
    rw [hancs_len] at hFs; omega
  · apply LayeredCircuit.toCLM_selfAdjoint_of_involutive
    intro x
    simp only [C, LayeredCircuit.eval_append, F.eval_toLayeredCircuit_ket]
    rw [hLccz_eval, map_smul, F.reverse.eval_toLayeredCircuit_ket, F.run_reverse_run,
      map_smul, F.eval_toLayeredCircuit_ket, map_smul, hLccz_eval, smul_smul,
      ← Finset.prod_mul_distrib]
    have hprod1 : (∏ i : Fin n,
        (if F.run x (a i) && F.run x (c i) && F.run x (t i) then (-1 : ℂ) else 1) *
        (if F.run x (a i) && F.run x (c i) && F.run x (t i) then (-1 : ℂ) else 1)) = 1 :=
      Finset.prod_eq_one fun i _ => by split_ifs <;> ring
    rw [hprod1, one_smul, F.reverse.eval_toLayeredCircuit_ket, F.run_reverse_run]
  · intro s hanc
    have hanc' : ∀ q ∈ ancs, s q = false := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨j, _, rfl⟩
      exact hanc j
    simp only [C, LayeredCircuit.eval_append, F.eval_toLayeredCircuit_ket]
    rw [hLccz_eval, map_smul, F.reverse.eval_toLayeredCircuit_ket, F.run_reverse_run]
    congr 1
    rw [hFrun s hanc']
    have ha_mem : ∀ j : Fin n, a j ∈ ancs := fun j =>
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    have hc_not : ∀ j : Fin n, c j ∉ ancs := fun j hm => by
      rcases List.mem_map.mp hm with ⟨k, _, hk⟩
      have := congrArg Fin.val hk; simp [c] at this; omega
    have ht_not : ∀ j : Fin n, t j ∉ ancs := fun j hm => by
      rcases List.mem_map.mp hm with ⟨k, _, hk⟩
      have := congrArg Fin.val hk; simp [t] at this; omega
    unfold selectPhase
    have hfl : (if h : n < n + 1 then s ⟨n, by omega⟩
        else s ⟨2 * n + 1 + (n - (n + 1)), by omega⟩) = s flag := by
      simp [flag]
    simp only [hfl]
    cases hsf : s flag
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply Finset.prod_eq_one
      intro j _
      simp [ha_mem j]
    · simp only [↓reduceIte]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hj1 : j.val < n + 1 := by omega
      have hj2 : ¬(n + 1 + j.val ≤ n) := by omega
      simp [ha_mem j, hc_not j, ht_not j, hj1, hj2, c, t]

/-! ### SPUE of `1 - 2 p L_n` (Appendix B.4, Proposition `prop:spue_1m2pLn`) -/

/-- Semantic decomposition of `psiState n` into its flagged `|β_n⟩|1⟩` and `|γ_n⟩|0⟩` parts. -/
theorem psiState_eq {n : ℕ} (hn : 1 ≤ n) :
    psiState n =
      ((Real.sqrt (overlapProb n) : ℝ) : ℂ) • withFlag (betaState n) true +
      ((Real.sqrt (1 - overlapProb n) : ℝ) : ℂ) • withFlag (gammaState n) false := by
  ext y
  rw [psiState_apply hn, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, withFlag_apply, withFlag_apply]
  have hdec := congrArg (fun ψ : Qubits n => ψ.ofLp (y ∘ Fin.castSucc)) (alphaState_decomp hn)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hdec
  by_cases hw : hammingWeight (y ∘ Fin.castSucc) = 1
  · rcases (hammingWeight_eq_one_iff (y ∘ Fin.castSucc)).mp hw with ⟨k, hk⟩
    have hgam : (gammaState n).ofLp (y ∘ Fin.castSucc) = 0 := by
      rw [hk]; exact gammaState_apply_oneHot k
    rw [hgam, mul_zero, add_zero] at hdec
    cases hf : y (Fin.last n) <;> simp [hw, hgam, hdec]
  · have hbet : (betaState n).ofLp (y ∘ Fin.castSucc) = 0 :=
      betaState_apply_of_hammingWeight_ne_one hw
    rw [hbet, mul_zero, zero_add] at hdec
    cases hf : y (Fin.last n) <;> simp [hw, hbet, hdec]

/-- General SPUE identity for `selectOp n` projected onto any flagged state
`√p |β_n⟩|1⟩ + √(1 - p) |γ⟩|0⟩` with `p ∈ [0, 1]` and unit `γ : Qubits n`:
`(S_n, |ψ⟩)` is an isometric SPUE of `1 - 2 p L_n`. -/
theorem isIsoSPUE_selectOp_flagged {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {γ : Qubits n} (hγ : ‖γ‖ = 1) :
    let ψ : Qubits (n + 1) :=
      ((Real.sqrt p : ℝ) : ℂ) • withFlag (betaState n) true +
      ((Real.sqrt (1 - p) : ℝ) : ℂ) • withFlag γ false
    IsIsoSPUE (selectOp n) (stateProjIso ψ)
      (1 - ((2 * p : ℝ) : ℂ) • matrixToCLM (linearOp n)) := by
  intro ψ
  have horth : inner ℂ (withFlag (betaState n) true) (withFlag γ false) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    apply Finset.sum_eq_zero; intro y _
    cases hf : y (Fin.last n) <;> simp [withFlag_apply, hf]
  have hnorm_ψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      have h1 := norm_add_sq (𝕜 := ℂ)
        (((Real.sqrt p : ℝ) : ℂ) • withFlag (betaState n) true)
        (((Real.sqrt (1 - p) : ℝ) : ℂ) • withFlag γ false)
      have hi : inner ℂ (((Real.sqrt p : ℝ) : ℂ) • withFlag (betaState n) true)
          (((Real.sqrt (1 - p) : ℝ) : ℂ) • withFlag γ false) = 0 := by
        rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
      rw [hi, RCLike.zero_re, mul_zero, add_zero] at h1
      have hsq' : ‖ψ‖ ^ 2 =
          ‖((Real.sqrt p : ℝ) : ℂ) • withFlag (betaState n) true‖ ^ 2 +
          ‖((Real.sqrt (1 - p) : ℝ) : ℂ) • withFlag γ false‖ ^ 2 := by
        simpa [ψ, sq] using h1
      rw [hsq', norm_smul, norm_smul, norm_withFlag, norm_withFlag, norm_betaState hn, hγ,
        mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt hp0, Real.sq_sqrt (by linarith)]
      ring
    nlinarith [norm_nonneg ψ]
  refine ⟨⟨⟨selectOp_mem_unitary n, isPartialIsometry_stateProjIso hnorm_ψ,
    isPartialIsometry_stateProjIso hnorm_ψ, ?_⟩, selectOp_adjoint n⟩,
    adjoint_stateProjIso_comp_self hnorm_ψ⟩
  apply clm_ext_inner_ket
  intro y x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  have hS_apply : ∀ u : Fin (n + 1) → Bool,
      selectPhase n (Fin.append u x) =
        if u (Fin.last n) then
          ∏ j : Fin n, if u (Fin.castSucc j) && x j then (-1 : ℂ) else 1
        else 1 := by
    intro u
    unfold selectPhase
    have hfl : Fin.append u x ⟨n, by omega⟩ = u (Fin.last n) := by
      have : (⟨n, by omega⟩ : Fin ((n + 1) + n)) = Fin.castAdd n (Fin.last n) := Fin.ext rfl
      rw [this, Fin.append_left]
    rw [hfl]
    split_ifs with hf
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hc : Fin.append u x ⟨j.val, by omega⟩ = u (Fin.castSucc j) := by
        have : (⟨j.val, by omega⟩ : Fin ((n + 1) + n)) = Fin.castAdd n (Fin.castSucc j) :=
          Fin.ext rfl
        rw [this, Fin.append_left]
      have ht : Fin.append u x (Fin.natAdd (n + 1) j) = x j := Fin.append_right u x j
      rw [hc, ht]
    · rfl
  have hLHS : inner ℂ (stateProjIso ψ (ket y)) (selectOp n (stateProjIso ψ (ket x))) =
      if y = x then
        ∑ u : Fin (n + 1) → Bool,
          (star (ψ.ofLp u) * ψ.ofLp u) * selectPhase n (Fin.append u x)
      else 0 := by
    have hexp : ∀ z : Fin n → Bool,
        stateProjIso ψ (ket z) = ∑ u : Fin (n + 1) → Bool, ψ.ofLp u • ket (Fin.append u z) := by
      intro z
      conv_lhs => rw [← sum_smul_ket ψ]
      ext w
      rw [stateProjIso_apply, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply,
        Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc]
      congr 1
      exact congrArg (fun v : Qubits ((n + 1) + n) => v.ofLp w) (stateProjIso_ket u z)
    rw [hexp y, hexp x, map_sum, sum_inner]
    simp_rw [map_smul, selectOp_ket, smul_smul, inner_sum, inner_smul_left, inner_smul_right]
    by_cases hyx : y = x
    · subst hyx; rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single u]
      · have hkk : inner ℂ (ket (Fin.append u y)) (ket (Fin.append u y)) = 1 := by
          rw [inner_self_eq_norm_sq_to_K, norm_ket]; simp
        rw [hkk, mul_one]; simp only [starRingEnd_apply]; ring
      · intro v _ hvu
        have hne : Fin.append u y ≠ Fin.append v y := fun h => hvu <| by
          ext i; have := congrFun h (Fin.castAdd n i); simpa [Fin.append_left] using this.symm
        have hkk : inner ℂ (ket (Fin.append u y)) (ket (Fin.append v y)) = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          apply Finset.sum_eq_zero; intro w _
          by_cases hw : w = Fin.append u y
          · subst hw; simp [ket_apply, hne]
          · simp [ket_apply, hw]
        rw [hkk, mul_zero, mul_zero]
      · intro hu; exact (hu (Finset.mem_univ u)).elim
    · rw [ite_eq_right hyx]
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro v _
      have hne : Fin.append u y ≠ Fin.append v x := fun h => hyx <| by
        ext j; have := congrFun h (Fin.natAdd (n + 1) j); simpa [Fin.append_right] using this
      have hkk : inner ℂ (ket (Fin.append u y)) (ket (Fin.append v x)) = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        apply Finset.sum_eq_zero; intro w _
        by_cases hw : w = Fin.append u y
        · subst hw; simp [ket_apply, hne]
        · simp [ket_apply, hw]
      rw [hkk, mul_zero, mul_zero]
  rw [hLHS]
  have hRHS : inner ℂ (ket y) ((1 - ((2 * p : ℝ) : ℂ) • matrixToCLM (linearOp n)) (ket x)) =
      if y = x then
        1 - ((2 * p : ℝ) : ℂ) * (((1 - ((2 : ℝ)⁻¹) ^ n)⁻¹ : ℝ) : ℂ) * (dyadic x : ℂ)
      else 0 := by
    rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, inner_sub_right,
      inner_smul_right]
    change inner ℂ (ket y) (ket x) -
      ((2 * p : ℝ) : ℂ) * inner ℂ (ket y) (matrixToCLM (linearOp n) (ket x)) = _
    have hL : linearOp n = Matrix.diagonal
        (fun z => (((1 - ((2 : ℝ)⁻¹) ^ n)⁻¹ : ℝ) : ℂ) * (dyadic z : ℂ)) := by
      ext a b; by_cases h : a = b
      · subst h; simp [linearOp_apply, Complex.ofReal_mul]
      · simp [linearOp_apply, h]
    rw [hL, matrixToCLM_diagonal_ket, inner_smul_right]
    by_cases hyx : y = x
    · subst hyx
      have hkk : inner ℂ (ket y) (ket y) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, norm_ket]; simp
      rw [ite_eq_left rfl, hkk]; ring
    · have hkk : inner ℂ (ket y) (ket x) = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        apply Finset.sum_eq_zero; intro w _
        by_cases hw : w = y
        · subst hw; simp [ket_apply, hyx]
        · simp [ket_apply, hw]
      rw [ite_eq_right hyx, hkk]; ring
  rw [hRHS]
  by_cases hyx : y = x
  · subst hyx; rw [ite_eq_left rfl, ite_eq_left rfl]
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun u => (u (Fin.last n), u ∘ Fin.castSucc)
        invFun := fun q => Fin.snoc (α := fun _ => Bool) q.2 q.1
        left_inv := fun u => by ext i; cases i using Fin.lastCases <;> simp [Fin.snoc]
        right_inv := fun q => by ext <;> simp [Fin.snoc] }
    rw [Fintype.sum_equiv e _
      (fun q : Bool × (Fin n → Bool) =>
        (star (ψ.ofLp (e.symm q)) * ψ.ofLp (e.symm q)) *
          selectPhase n (Fin.append (e.symm q) y))
      (fun u => by simp)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue : ∑ w : Fin n → Bool,
        (star (ψ.ofLp (e.symm (true, w))) * ψ.ofLp (e.symm (true, w))) *
          selectPhase n (Fin.append (e.symm (true, w)) y) =
        (p : ℂ) * (1 - 2 * (((1 - ((2 : ℝ)⁻¹) ^ n)⁻¹ : ℝ) : ℂ) * (dyadic y : ℂ)) := by
      have hterm : ∀ w : Fin n → Bool,
          (star (ψ.ofLp (e.symm (true, w))) * ψ.ofLp (e.symm (true, w))) *
            selectPhase n (Fin.append (e.symm (true, w)) y) =
          if ∃ k : Fin n, w = oneHot k then
            (p : ℂ) * (star ((betaState n).ofLp w) * (betaState n).ofLp w) *
              (∏ j : Fin n, if w j && y j then (-1 : ℂ) else 1)
          else 0 := by
        intro w
        have hlast : e.symm (true, w) (Fin.last n) = true := by simp [e, Fin.snoc]
        have hcast : e.symm (true, w) ∘ Fin.castSucc = w := by ext i; simp [e, Fin.snoc]
        have hψ : ψ.ofLp (e.symm (true, w)) = ((Real.sqrt p : ℝ) : ℂ) * (betaState n).ofLp w := by
          simp [ψ, withFlag_apply, hlast, hcast]
        rw [hS_apply, hlast, ite_eq_left rfl, hψ]
        have hcast_i : ∀ j : Fin n, e.symm (true, w) (Fin.castSucc j) = w j := fun j =>
          congrFun hcast j
        simp_rw [hcast_i]
        by_cases hw : ∃ k : Fin n, w = oneHot k
        · rw [ite_eq_left hw]
          have hsp : star ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt hp0]
          calc
            (star (((Real.sqrt p : ℝ) : ℂ) * (betaState n).ofLp w) *
                (((Real.sqrt p : ℝ) : ℂ) * (betaState n).ofLp w)) *
                (∏ j : Fin n, if w j && y j then (-1 : ℂ) else 1)
              = (star ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ)) *
                  (star ((betaState n).ofLp w) * (betaState n).ofLp w) *
                  (∏ j : Fin n, if w j && y j then (-1 : ℂ) else 1) := by
                rw [star_mul']; ring
            _ = _ := by rw [hsp]
        · rw [ite_eq_right hw]
          have hne1 : hammingWeight w ≠ 1 := fun h => hw ((hammingWeight_eq_one_iff w).mp h)
          rw [betaState_apply_of_hammingWeight_ne_one hne1]; simp
      simp_rw [hterm]
      have hsum_k : (∑ w : Fin n → Bool,
          if ∃ k : Fin n, w = oneHot k then
            (p : ℂ) * (star ((betaState n).ofLp w) * (betaState n).ofLp w) *
              (∏ j : Fin n, if w j && y j then (-1 : ℂ) else 1)
          else 0) =
          ∑ k : Fin n,
            (p : ℂ) * (star ((betaState n).ofLp (oneHot k)) * (betaState n).ofLp (oneHot k)) *
              (if y k then (-1 : ℂ) else 1) := by
        rw [← Finset.sum_filter]
        have himg : Finset.univ.filter (fun w : Fin n → Bool => ∃ k : Fin n, w = oneHot k) =
            Finset.univ.image (oneHot (n := n)) := by
          ext w; simp [eq_comm]
        rw [himg, Finset.sum_image (fun i _ j _ h => oneHot_injective n h)]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        rw [Finset.prod_eq_single k]
        · simp
        · intro j _ hjk; simp [oneHot_of_ne hjk]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      rw [hsum_k]
      have hpauli := congrArg (fun M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ => M y y)
        (prop_pauli_decomposition hn)
      have hpZ : ∀ k : Fin n, pauliZOn n k y y = if y k then (-1 : ℂ) else 1 := by
        intro k
        rw [pauliZOn_eq_placedZ]
        have h := congrArg (fun v : Qubits n => v.ofLp y) (eval_placedZ_ket k y)
        cases hyk : y k <;> simpa [PlacedGate.eval_ket_apply, ket_apply, hyk] using h
      simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, Matrix.one_apply_eq,
        linearOp_apply, hpZ, smul_eq_mul, ↓reduceIte, Complex.ofReal_mul] at hpauli
      have hbeta_sq : ∀ k : Fin n,
          star ((betaState n).ofLp (oneHot k)) * (betaState n).ofLp (oneHot k) =
            (((1 - ((2 : ℝ)⁻¹) ^ n)⁻¹ : ℝ) : ℂ) * ((((2 : ℝ)⁻¹) ^ (k.val + 1) : ℝ) : ℂ) := by
        intro k
        rw [betaState_apply_oneHot]
        have hpos : 0 < 1 - ((2 : ℝ)⁻¹) ^ n := by
          have : ((2 : ℝ)⁻¹) ^ n ≤ 2⁻¹ := by
            calc ((2 : ℝ)⁻¹) ^ n ≤ ((2 : ℝ)⁻¹) ^ 1 :=
                  pow_le_pow_of_le_one (by positivity) (by norm_num) hn
              _ = 2⁻¹ := pow_one _
          linarith
        rw [← Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        congr 1
        calc
          ((Real.sqrt (1 - ((2 : ℝ)⁻¹) ^ n))⁻¹ * Real.sqrt (((2 : ℝ)⁻¹) ^ (k.val + 1))) *
              ((Real.sqrt (1 - ((2 : ℝ)⁻¹) ^ n))⁻¹ * Real.sqrt (((2 : ℝ)⁻¹) ^ (k.val + 1)))
            = ((Real.sqrt (1 - ((2 : ℝ)⁻¹) ^ n)) * (Real.sqrt (1 - ((2 : ℝ)⁻¹) ^ n)))⁻¹ *
                (Real.sqrt (((2 : ℝ)⁻¹) ^ (k.val + 1)) *
                  Real.sqrt (((2 : ℝ)⁻¹) ^ (k.val + 1))) := by
              ring
          _ = (1 - ((2 : ℝ)⁻¹) ^ n)⁻¹ * ((2 : ℝ)⁻¹) ^ (k.val + 1) := by
              rw [Real.mul_self_sqrt (le_of_lt hpos), Real.mul_self_sqrt (by positivity)]
      simp_rw [hbeta_sq]
      calc
        ∑ k : Fin n,
            (p : ℂ) * ((((1 - ((2 : ℝ)⁻¹) ^ n)⁻¹ : ℝ) : ℂ) *
              ((((2 : ℝ)⁻¹) ^ (k.val + 1) : ℝ) : ℂ)) * (if y k then (-1 : ℂ) else 1)
          = (p : ℂ) * ((((1 - ((2 : ℝ)⁻¹) ^ n)⁻¹ : ℝ) : ℂ) *
              ∑ k : Fin n, ((((2 : ℝ)⁻¹) ^ (k.val + 1) : ℝ) : ℂ) *
                (if y k then (-1 : ℂ) else 1)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = (p : ℂ) * (1 - 2 * ((((1 - ((2 : ℝ)⁻¹) ^ n)⁻¹ : ℝ) : ℂ) * (dyadic y : ℂ))) := by
            simp only [Complex.ofReal_pow]; rw [hpauli]
        _ = (p : ℂ) * (1 - 2 * (((1 - ((2 : ℝ)⁻¹) ^ n)⁻¹ : ℝ) : ℂ) * (dyadic y : ℂ)) := by ring
    have hfalse : ∑ w : Fin n → Bool,
        (star (ψ.ofLp (e.symm (false, w))) * ψ.ofLp (e.symm (false, w))) *
          selectPhase n (Fin.append (e.symm (false, w)) y) = ((1 - p : ℝ) : ℂ) := by
      have hterm : ∀ w : Fin n → Bool,
          (star (ψ.ofLp (e.symm (false, w))) * ψ.ofLp (e.symm (false, w))) *
            selectPhase n (Fin.append (e.symm (false, w)) y) =
          ((1 - p : ℝ) : ℂ) * (star (γ.ofLp w) * γ.ofLp w) := by
        intro w
        have hlast : e.symm (false, w) (Fin.last n) = false := by simp [e, Fin.snoc]
        have hcast : e.symm (false, w) ∘ Fin.castSucc = w := by ext i; simp [e, Fin.snoc]
        have hψ : ψ.ofLp (e.symm (false, w)) = ((Real.sqrt (1 - p) : ℝ) : ℂ) * γ.ofLp w := by
          simp [ψ, withFlag_apply, hlast, hcast]
        rw [hS_apply, hlast, ite_eq_right Bool.false_ne_true, mul_one, hψ, star_mul']
        have hsp : star ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) =
            ((1 - p : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (by linarith)]
        calc
          star ((Real.sqrt (1 - p) : ℝ) : ℂ) * star (γ.ofLp w) *
              (((Real.sqrt (1 - p) : ℝ) : ℂ) * γ.ofLp w)
            = (star ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ)) *
                (star (γ.ofLp w) * γ.ofLp w) := by ring
          _ = ((1 - p : ℝ) : ℂ) * (star (γ.ofLp w) * γ.ofLp w) := by rw [hsp]
      simp_rw [hterm, ← Finset.mul_sum]
      have hγ_sum : ∑ w : Fin n → Bool, star (γ.ofLp w) * γ.ofLp w = 1 := by
        have h1 : inner ℂ γ γ = 1 := by rw [inner_self_eq_norm_sq_to_K, hγ]; simp
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [Pi.star_apply, mul_comm]
      rw [hγ_sum, mul_one]
    rw [htrue, hfalse]
    push_cast
    ring
  · rw [ite_eq_right hyx, ite_eq_right hyx]

/-- **Proposition `prop:spue_1m2pLn` (`main.tex` lines 878–884)**:
`(S_n, |ψ_n⟩)` is an isometric SPUE of `1 - 2 p_n L_n`. -/
theorem prop_spue_1m2pLn {n : ℕ} (hn : 1 ≤ n) :
    IsIsoSPUE (selectOp n) (stateProjIso (psiState n))
      (1 - ((2 * overlapProb n : ℝ) : ℂ) • matrixToCLM (linearOp n)) := by
  have hp0 : 0 ≤ overlapProb n := overlapProb_nonneg n
  have hp1 : overlapProb n ≤ 1 := by linarith [overlapProb_le_two_thirds hn]
  rw [psiState_eq hn]
  exact isIsoSPUE_selectOp_flagged hn hp0 hp1 (norm_gammaState hn)

end

end Papers.arxiv_2603_16527
