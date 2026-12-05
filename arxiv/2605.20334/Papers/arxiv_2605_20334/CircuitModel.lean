module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danial Motlagh, Matthew Pocrnic, "Halving
   the cost of QROM", arXiv:2605.20334, https://arxiv.org/abs/2605.20334. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Adaptive Clifford + Toffoli Quantum Circuit Model

This module defines an adaptive quantum circuit model over `Cslib.Quantum.Qubits n`
(`CslibFrontier.Computability.Circuit.Quantum.Basic`) supporting:

- Clifford gates (`X`, `Z`, `H`, `CNOT`, `CZ`) with Toffoli cost `0`,
- the non-Clifford Toffoli gate (`Cslib.Quantum.Gate.toffoli`) with Toffoli cost `1`, and
- mid-circuit computational-basis projective measurements with classical adaptive branching
  (needed for Gidney's measurement-based logical-AND uncomputation and unary iteration in
  `arXiv:2605.20334`).

Every gate denotes a genuine unitary operator in `Matrix.unitaryGroup (Fin n → Bool) ℂ` acting on
`Cslib.Quantum.Qubits n`, and every adaptive circuit denotes its exact list of Kraus branch
operators `Qubits n →ₗ[ℂ] Qubits n`.

## Main definitions

- `Papers.arxiv_2605_20334.gateZ`, `Papers.arxiv_2605_20334.gateCZ`: Pauli `Z` and
  controlled-`Z` unitary gates on `1` and `2` qubits.
- `Papers.arxiv_2605_20334.AdaptiveOp`, `Papers.arxiv_2605_20334.AdaptiveCircuit`:
  Clifford + Toffoli + mid-circuit measurement circuits on `n` qubits.
- `Papers.arxiv_2605_20334.toffoliCount`: exact Toffoli gate count (worst-case over measurement
  branches; `0` for all Clifford gates and measurement-based uncomputations).
- `Papers.arxiv_2605_20334.circuitBranches`: Kraus branch linear operators of an adaptive circuit.
- `Papers.arxiv_2605_20334.RealizesOn`: deterministic realization of a phase-and-permutation
  transformation on a basis-state domain across all measurement trajectories.

## Main results

- `Papers.arxiv_2605_20334.sum_norm_sq_circuitBranches`: exact probability conservation
  (trace preservation) for every adaptive circuit and quantum state.
- `Papers.arxiv_2605_20334.RealizesOn.eval_superposition`: deterministic realization on basis
  states lifts by `ℂ`-linearity to arbitrary superpositions on every measurement branch.
- `Papers.arxiv_2605_20334.RealizesOn.append`: compositionality of deterministic realization.
-/

public section

namespace Papers.arxiv_2605_20334

open Cslib.Quantum Matrix

/-! ### Diagonal Clifford gates `Z` and `CZ` -/

/-- The single-qubit Pauli `Z` gate `diag(1, -1)` as a unitary in `Cslib.Quantum.Gate 1`. -/
noncomputable def gateZ : Gate 1 :=
  ⟨diagonal fun x : Fin 1 → Bool ↦ if x 0 then (-1 : ℂ) else 1, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1 with x : 1
    cases h : x 0 <;> simp [h]⟩

/-- The two-qubit controlled-`Z` gate `diag(1, 1, 1, -1)` as a unitary in `Cslib.Quantum.Gate 2`. -/
noncomputable def gateCZ : Gate 2 :=
  ⟨diagonal fun x : Fin 2 → Bool ↦ if x 0 && x 1 then (-1 : ℂ) else 1, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1 with x : 1
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1]⟩

/-- Wire embedding of a single qubit into an `n`-qubit register. -/
def wireEmb1 {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n :=
  ⟨![t], fun i j _ ↦ Subsingleton.elim i j⟩

/-- Wire embedding of two distinct qubits into an `n`-qubit register. -/
def wireEmb2 {n : ℕ} (c t : Fin n) (hct : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨![c, t], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hct
    · exact absurd hij.symm hct
    · rfl⟩

/-- Wire embedding of three pairwise distinct qubits into an `n`-qubit register. -/
def wireEmb3 {n : ℕ} (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    Fin 3 ↪ Fin n :=
  ⟨![c₁, c₂, t], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h₁₂
    · exact absurd hij h₁t
    · exact absurd hij.symm h₁₂
    · rfl
    · exact absurd hij h₂t
    · exact absurd hij.symm h₁t
    · exact absurd hij.symm h₂t
    · rfl⟩

/-- The placed single-qubit `X` (NOT) gate on wire `t`. -/
noncomputable def placedX {n : ℕ} (t : Fin n) : PlacedGate n :=
  ⟨1, Gate.not, wireEmb1 t⟩

/-- The placed single-qubit `Z` gate on wire `t`. -/
noncomputable def placedZ {n : ℕ} (t : Fin n) : PlacedGate n :=
  ⟨1, gateZ, wireEmb1 t⟩

/-- The placed single-qubit Hadamard gate on wire `t`. -/
noncomputable def placedH {n : ℕ} (t : Fin n) : PlacedGate n :=
  ⟨1, Gate.hadamard, wireEmb1 t⟩

/-- The placed `CNOT` gate with control `c` and target `t`. -/
noncomputable def placedCNOT {n : ℕ} (c t : Fin n) (hct : c ≠ t) : PlacedGate n :=
  ⟨2, Gate.cnot, wireEmb2 c t hct⟩

/-- The placed `CZ` gate on wires `c` and `t`. -/
noncomputable def placedCZ {n : ℕ} (c t : Fin n) (hct : c ≠ t) : PlacedGate n :=
  ⟨2, gateCZ, wireEmb2 c t hct⟩

/-- The placed Toffoli (`CCNOT`) gate with controls `c₁`, `c₂` and target `t`. -/
noncomputable def placedToffoli {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) : PlacedGate n :=
  ⟨3, Gate.toffoli, wireEmb3 c₁ c₂ t h₁₂ h₁t h₂t⟩

private theorem splitEquiv_symm_update_local {n k : ℕ} (A : Fin k ↪ Fin n)
    (x : Fin n → Bool) (i : Fin k) (b : Bool) :
    (splitEquiv A).symm (Function.update (x ∘ A) i b, (splitEquiv A x).2) =
      Function.update x (A i) b := by
  funext j
  by_cases hj : ∃ i', A i' = j
  · obtain ⟨i', rfl⟩ := hj
    rw [splitEquiv_symm_apply_wire]
    simp only [Function.update_apply, A.injective.eq_iff, Function.comp_apply]
  · rw [splitEquiv_symm_apply_of_not _ _ _ _ hj, splitEquiv_apply_snd,
      Function.update_of_ne fun h ↦ hj ⟨i, h.symm⟩]

private theorem eval_ofInvolutive_ket {n k : ℕ} (f : (Fin k → Bool) → Fin k → Bool)
    (hf : Function.Involutive f) (A : Fin k ↪ Fin n) (i : Fin k)
    (g : (Fin k → Bool) → Bool) (hfg : ∀ z, f z = Function.update z i (g z))
    (x : Fin n → Bool) :
    (PlacedGate.mk k (Gate.ofInvolutive f hf) A).eval (ket x) =
      ket (Function.update x (A i) (g (x ∘ A))) := by
  change (PlacedGate.mk k (Gate.ofPerm (hf.toPerm f)) A).eval (ket x) = _
  rw [PlacedGate.eval_ofPerm_ket]
  have h1 : hf.toPerm f (x ∘ A) = Function.update (x ∘ A) i (g (x ∘ A)) := hfg (x ∘ A)
  rw [h1, splitEquiv_symm_update_local]

/-- Action of `placedX t` on a computational basis state `|x⟩`. -/
theorem eval_placedX_ket {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    (placedX t).eval (ket x) = ket (Function.update x t (!x t)) := by
  unfold placedX Gate.not
  refine (eval_ofInvolutive_ket _ _ (wireEmb1 t) 0 (fun z ↦ !z 0) (fun z ↦ ?_) x).trans ?_
  · funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  · rfl

/-- Action of `placedCNOT c t hct` on a computational basis state `|x⟩`. -/
theorem eval_placedCNOT_ket {n : ℕ} (c t : Fin n) (hct : c ≠ t) (x : Fin n → Bool) :
    (placedCNOT c t hct).eval (ket x) = ket (Function.update x t (x t ^^ x c)) := by
  unfold placedCNOT Gate.cnot
  exact eval_ofInvolutive_ket _ _ (wireEmb2 c t hct) 1 (fun z ↦ z 1 ^^ z 0) (fun _ ↦ rfl) x

/-- Action of `placedToffoli c₁ c₂ t` on a computational basis state `|x⟩`. -/
theorem eval_placedToffoli_ket {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) (x : Fin n → Bool) :
    (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).eval (ket x) =
      ket (Function.update x t (x t ^^ (x c₁ && x c₂))) := by
  unfold placedToffoli Gate.toffoli
  exact eval_ofInvolutive_ket _ _ (wireEmb3 c₁ c₂ t h₁₂ h₁t h₂t) 2
    (fun z ↦ z 2 ^^ (z 0 && z 1)) (fun _ ↦ rfl) x

private theorem eval_diagonal_ket {n k : ℕ} (A : Fin k ↪ Fin n)
    (d : (Fin k → Bool) → ℂ) (hd : diagonal d ∈ unitaryGroup (Fin k → Bool) ℂ)
    (x : Fin n → Bool) :
    (PlacedGate.mk k ⟨diagonal d, hd⟩ A).eval (ket x) = d (x ∘ A) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, WithLp.ofLp_smul, Pi.smul_apply,
    ket_apply, smul_eq_mul]
  change (if ∀ j, (¬∃ i, A i = j) → y j = x j then diagonal d (y ∘ A) (x ∘ A) else 0) = _
  by_cases hyx : y = x
  · subst hyx
    simp
  · rw [ite_eq_right hyx, mul_zero]
    split_ifs with h1
    · rw [diagonal_apply_ne]
      intro h2
      apply hyx
      funext j
      by_cases hj : ∃ i, A i = j
      · obtain ⟨i, rfl⟩ := hj
        exact congrFun h2 i
      · exact h1 j hj
    · rfl

/-- Action of `placedZ t` on a computational basis state `|x⟩`. -/
theorem eval_placedZ_ket {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    (placedZ t).eval (ket x) = (if x t then (-1 : ℂ) else 1) • ket x := by
  unfold placedZ gateZ
  exact eval_diagonal_ket (wireEmb1 t) _ _ x

/-- Action of `placedCZ c t hct` on a computational basis state `|x⟩`. -/
theorem eval_placedCZ_ket {n : ℕ} (c t : Fin n) (hct : c ≠ t) (x : Fin n → Bool) :
    (placedCZ c t hct).eval (ket x) = (if x c && x t then (-1 : ℂ) else 1) • ket x := by
  unfold placedCZ gateCZ
  exact eval_diagonal_ket (wireEmb2 c t hct) _ _ x

/-- Action of `placedH t` on a computational basis state `|x⟩`. -/
theorem eval_placedH_ket {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    (placedH t).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update x t false) +
        ((if x t then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
          ket (Function.update x t true) := by
  ext y
  unfold placedH
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i, wireEmb1 t i = j) → y j = x j then
      (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (y ∘ wireEmb1 t) (x ∘ wireEmb1 t) else 0) = _
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, ket_apply,
    smul_eq_mul]
  have hcond : (∀ j, (¬∃ i, wireEmb1 t i = j) → y j = x j) ↔ ∀ j ≠ t, y j = x j := by
    refine forall_congr' fun j ↦ ⟨fun h hj ↦ h ?_, fun h hj ↦ h ?_⟩
    · rintro ⟨i, rfl⟩
      exact hj (by rw [Subsingleton.elim i 0]; rfl)
    · rintro rfl
      exact hj ⟨0, rfl⟩
  by_cases hagree : ∀ j ≠ t, y j = x j
  · rw [ite_eq_left (hcond.mpr hagree), Gate.hadamard_apply]
    have hcomp0 : (y ∘ wireEmb1 t) 0 = y t := rfl
    have hcomp1 : (x ∘ wireEmb1 t) 0 = x t := rfl
    rw [hcomp0, hcomp1]
    have heqF : (y = Function.update x t false) ↔ y t = false := by
      rw [Function.eq_update_iff]
      exact and_iff_left hagree
    have heqT : (y = Function.update x t true) ↔ y t = true := by
      rw [Function.eq_update_iff]
      exact and_iff_left hagree
    simp only [heqF, heqT]
    cases hy : y t <;> cases hx : x t <;> simp
  · rw [ite_eq_right (mt hcond.mp hagree)]
    have hneF : y ≠ Function.update x t false := fun h ↦
      hagree fun j hj ↦ by rw [h, Function.update_of_ne hj]
    have hneT : y ≠ Function.update x t true := fun h ↦
      hagree fun j hj ↦ by rw [h, Function.update_of_ne hj]
    simp [hneF, hneT]

/-! ### Computational-basis projective measurement -/

/-- Orthogonal projection `Π_{t, b}` of `Qubits n` onto basis states with qubit `t` equal to `b`. -/
noncomputable def projQubit {n : ℕ} (t : Fin n) (b : Bool) : Qubits n →ₗ[ℂ] Qubits n where
  toFun ψ := WithLp.toLp 2 fun x ↦ if x t = b then ψ.ofLp x else 0
  map_add' ψ φ := by
    ext x
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c ψ := by
    ext x
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- Action of `projQubit t b` on a computational basis state `|x⟩`. -/
theorem projQubit_ket {n : ℕ} (t : Fin n) (b : Bool) (x : Fin n → Bool) :
    projQubit t b (ket x) = if x t = b then ket x else 0 := by
  ext y
  change (if y t = b then (ket x).ofLp y else 0) = _
  split_ifs with h1 h2 h2
  · rfl
  · simp only [ket_apply]
    split_ifs with hyx
    · exact absurd (hyx ▸ h1) h2
    · rfl
  · simp only [ket_apply]
    split_ifs with hyx
    · exact absurd (hyx.symm ▸ h2) h1
    · rfl
  · rfl

/-- The two orthogonal measurement projections on qubit `t` conserve squared norm. -/
theorem norm_sq_projQubit_add {n : ℕ} (t : Fin n) (ψ : Qubits n) :
    ‖projQubit t false ψ‖ ^ 2 + ‖projQubit t true ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change ‖if x t = false then ψ.ofLp x else 0‖ ^ 2 + ‖if x t = true then ψ.ofLp x else 0‖ ^ 2 =
    ‖ψ.ofLp x‖ ^ 2
  cases x t <;> simp

/-! ### Adaptive Clifford + Toffoli circuits -/

/-- Elementary operations of an adaptive Clifford + Toffoli circuit on `n` qubits:
Clifford gates (`x`, `z`, `h`, `cnot`, `cz`), the non-Clifford `toffoli` gate, and
mid-circuit computational-basis measurement `meas` with classical adaptive branches. -/
inductive AdaptiveOp (n : ℕ) : Type
  | x (t : Fin n) : AdaptiveOp n
  | z (t : Fin n) : AdaptiveOp n
  | h (t : Fin n) : AdaptiveOp n
  | cnot (c t : Fin n) (hct : c ≠ t) : AdaptiveOp n
  | cz (c t : Fin n) (hct : c ≠ t) : AdaptiveOp n
  | toffoli (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) : AdaptiveOp n
  | meas (t : Fin n) (onFalse onTrue : List (AdaptiveOp n)) : AdaptiveOp n

/-- An adaptive Clifford + Toffoli quantum circuit on `n` qubits (applied first to last). -/
abbrev AdaptiveCircuit (n : ℕ) := List (AdaptiveOp n)

mutual

/-- Worst-case Toffoli gate count of a single adaptive operation.
Every Clifford gate has count `0`, a Toffoli gate has count `1`, and a measurement takes the
maximum over its two classical feedback branches. -/
def opToffoliCount {n : ℕ} : AdaptiveOp n → ℕ
  | .x _ => 0
  | .z _ => 0
  | .h _ => 0
  | .cnot _ _ _ => 0
  | .cz _ _ _ => 0
  | .toffoli _ _ _ _ _ _ => 1
  | .meas _ b₀ b₁ => max (toffoliCount b₀) (toffoliCount b₁)

/-- Exact (worst-case) Toffoli gate count of an adaptive quantum circuit. -/
def toffoliCount {n : ℕ} : AdaptiveCircuit n → ℕ
  | [] => 0
  | op :: rest => opToffoliCount op + toffoliCount rest

end

@[simp] theorem opToffoliCount_x {n : ℕ} (t : Fin n) : opToffoliCount (.x t) = 0 := by
  simp [opToffoliCount]

@[simp] theorem opToffoliCount_z {n : ℕ} (t : Fin n) : opToffoliCount (.z t) = 0 := by
  simp [opToffoliCount]

@[simp] theorem opToffoliCount_h {n : ℕ} (t : Fin n) : opToffoliCount (.h t) = 0 := by
  simp [opToffoliCount]

@[simp] theorem opToffoliCount_cnot {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    opToffoliCount (.cnot c t hct) = 0 := by
  simp [opToffoliCount]

@[simp] theorem opToffoliCount_cz {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    opToffoliCount (.cz c t hct) = 0 := by
  simp [opToffoliCount]

@[simp] theorem opToffoliCount_toffoli {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    opToffoliCount (.toffoli c₁ c₂ t h₁₂ h₁t h₂t) = 1 := by
  simp [opToffoliCount]

@[simp] theorem opToffoliCount_meas {n : ℕ} (t : Fin n) (b₀ b₁ : AdaptiveCircuit n) :
    opToffoliCount (.meas t b₀ b₁) = max (toffoliCount b₀) (toffoliCount b₁) := by
  simp [opToffoliCount]

@[simp] theorem toffoliCount_nil {n : ℕ} : toffoliCount ([] : AdaptiveCircuit n) = 0 := by
  simp [toffoliCount]

@[simp] theorem toffoliCount_cons {n : ℕ} (op : AdaptiveOp n) (C : AdaptiveCircuit n) :
    toffoliCount (op :: C) = opToffoliCount op + toffoliCount C := by
  simp [toffoliCount]

/-- Sequential composition adds Toffoli counts. -/
@[simp] theorem toffoliCount_append {n : ℕ} (C D : AdaptiveCircuit n) :
    toffoliCount (C ++ D) = toffoliCount C + toffoliCount D := by
  induction C with
  | nil => simp
  | cons op rest ih => simp [ih, Nat.add_assoc]

/-- The Toffoli count of a flattened list of subcircuits is the sum of their Toffoli counts. -/
theorem toffoliCount_flatMap {n : ℕ} {α : Type*} (l : List α) (f : α → AdaptiveCircuit n) :
    toffoliCount (l.flatMap f) = (l.map fun a ↦ toffoliCount (f a)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [ih]

mutual

/-- The Kraus branch operators (`Qubits n →ₗ[ℂ] Qubits n`) of a single adaptive operation. -/
noncomputable def opBranches {n : ℕ} : AdaptiveOp n → List (Qubits n →ₗ[ℂ] Qubits n)
  | .x t => [(placedX t).eval.toLinearMap]
  | .z t => [(placedZ t).eval.toLinearMap]
  | .h t => [(placedH t).eval.toLinearMap]
  | .cnot c t hct => [(placedCNOT c t hct).eval.toLinearMap]
  | .cz c t hct => [(placedCZ c t hct).eval.toLinearMap]
  | .toffoli c₁ c₂ t h₁₂ h₁t h₂t => [(placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).eval.toLinearMap]
  | .meas t b₀ b₁ =>
    ((circuitBranches b₀).map fun K ↦ K.comp (projQubit t false)) ++
      ((circuitBranches b₁).map fun K ↦ K.comp (projQubit t true))

/-- The Kraus branch operators (`Qubits n →ₗ[ℂ] Qubits n`) of an adaptive circuit, ordered by
measurement trajectories. -/
noncomputable def circuitBranches {n : ℕ} : AdaptiveCircuit n → List (Qubits n →ₗ[ℂ] Qubits n)
  | [] => [LinearMap.id]
  | op :: rest =>
    (opBranches op).flatMap fun K₁ ↦ (circuitBranches rest).map fun K₂ ↦ K₂.comp K₁

end

@[simp] theorem circuitBranches_nil {n : ℕ} :
    circuitBranches ([] : AdaptiveCircuit n) = [LinearMap.id] := by
  simp [circuitBranches]

/-- Branch operators of a sequential composition `C ++ D`. -/
theorem circuitBranches_append {n : ℕ} (C D : AdaptiveCircuit n) :
    circuitBranches (C ++ D) =
      (circuitBranches C).flatMap fun K₁ ↦ (circuitBranches D).map fun K₂ ↦ K₂.comp K₁ := by
  induction C with
  | nil =>
    simp [circuitBranches]
  | cons op rest ih =>
    simp only [List.cons_append, circuitBranches, ih, List.flatMap_assoc, List.flatMap_map,
      List.map_flatMap, List.map_map]
    rfl

private theorem sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [ih]

/-- Exact probability conservation (trace preservation): the squared norms of the branch output
states sum to `‖ψ‖ ^ 2` for every adaptive circuit and input state `ψ`. -/
theorem sum_norm_sq_circuitBranches {n : ℕ} (C : AdaptiveCircuit n) (ψ : Qubits n) :
    ((circuitBranches C).map fun K ↦ ‖K ψ‖ ^ 2).sum = ‖ψ‖ ^ 2 := by
  exact auxC C ψ
where
  auxOp : (op : AdaptiveOp n) → ∀ ψ : Qubits n,
      ((opBranches op).map fun K ↦ ‖K ψ‖ ^ 2).sum = ‖ψ‖ ^ 2
    | .x t, ψ => by simp [opBranches]
    | .z t, ψ => by simp [opBranches]
    | .h t, ψ => by simp [opBranches]
    | .cnot c t hct, ψ => by simp [opBranches]
    | .cz c t hct, ψ => by simp [opBranches]
    | .toffoli c₁ c₂ t h₁₂ h₁t h₂t, ψ => by simp [opBranches]
    | .meas t b₀ b₁, ψ => by
      simp only [opBranches, List.map_append, List.sum_append, List.map_map, Function.comp_def,
        LinearMap.comp_apply]
      rw [auxC b₀ (projQubit t false ψ), auxC b₁ (projQubit t true ψ), norm_sq_projQubit_add]
  auxC : (C : AdaptiveCircuit n) → ∀ ψ : Qubits n,
      ((circuitBranches C).map fun K ↦ ‖K ψ‖ ^ 2).sum = ‖ψ‖ ^ 2
    | [], ψ => by simp [circuitBranches]
    | op :: rest, ψ => by
      simp only [circuitBranches]
      rw [sum_map_flatMap]
      have h1 : ((opBranches op).map fun K₁ ↦
          (((circuitBranches rest).map fun K₂ ↦ K₂.comp K₁).map fun K ↦ ‖K ψ‖ ^ 2).sum) =
          (opBranches op).map fun K₁ ↦ ‖K₁ ψ‖ ^ 2 := by
        refine List.map_congr_left fun K₁ _ ↦ ?_
        simp only [List.map_map, Function.comp_def, LinearMap.comp_apply]
        exact auxC rest (K₁ ψ)
      rw [h1, auxOp op ψ]

/-! ### Deterministic realization of phase-and-permutation transformations -/

/-- Uniform branch amplitude scale `((√2)⁻¹) ^ k` after `k` balanced binary measurements. -/
noncomputable def branchScale (k : ℕ) : ℂ :=
  ((((Real.sqrt 2)⁻¹ : ℝ) ^ k : ℝ) : ℂ)

@[simp] theorem branchScale_zero : branchScale 0 = 1 := by
  simp [branchScale]

@[simp] theorem branchScale_one : branchScale 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  simp [branchScale]

theorem branchScale_add (k₁ k₂ : ℕ) :
    branchScale (k₁ + k₂) = branchScale k₁ * branchScale k₂ := by
  simp [branchScale, pow_add]

/-- The squared norm of `branchScale k` is `(2 : ℝ)⁻¹ ^ k`. -/
theorem norm_sq_branchScale (k : ℕ) :
    ‖branchScale k‖ ^ 2 = ((2 : ℝ)⁻¹) ^ k := by
  rw [branchScale, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul, mul_comm,
    pow_mul, inv_pow, Real.sq_sqrt (by norm_num)]

/-- A circuit `C` **deterministically realizes** the transformation
`|x⟩ ↦ phase x • |F x⟩` on the basis-state domain `P` if there is a measurement depth `k` such
that `C` has `2 ^ k` Kraus branches and every branch maps `|x⟩` to
`branchScale k • (phase x • |F x⟩)` for all `x` satisfying `P x`. -/
def RealizesOn {n : ℕ} (C : AdaptiveCircuit n) (P : (Fin n → Bool) → Prop)
    (phase : (Fin n → Bool) → ℂ) (F : (Fin n → Bool) → (Fin n → Bool)) : Prop :=
  ∃ k : ℕ, (circuitBranches C).length = 2 ^ k ∧
    ∀ K ∈ circuitBranches C, ∀ x, P x →
      K (ket x) = branchScale k • (phase x • ket (F x))

/-- On any superposition supported on `P`, every measurement branch of a realizing circuit outputs
the exact target superposition scaled by the outcome-independent amplitude `branchScale k`
(with `2 ^ k` equally weighted branches). -/
theorem RealizesOn.eval_superposition {n : ℕ} {C : AdaptiveCircuit n}
    {P : (Fin n → Bool) → Prop} {phase : (Fin n → Bool) → ℂ}
    {F : (Fin n → Bool) → (Fin n → Bool)} (hC : RealizesOn C P phase F)
    {ι : Type*} (s : Finset ι) (coeff : ι → ℂ) (basis : ι → Fin n → Bool)
    (hP : ∀ i ∈ s, P (basis i)) :
    ∃ k : ℕ, (circuitBranches C).length = 2 ^ k ∧
      ∀ K ∈ circuitBranches C,
        K (∑ i ∈ s, coeff i • ket (basis i)) =
          branchScale k •
            ∑ i ∈ s, (coeff i * phase (basis i)) • ket (F (basis i)) := by
  obtain ⟨k, hlen, hket⟩ := hC
  refine ⟨k, hlen, fun K hK ↦ ?_⟩
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [map_smul, hket K hK (basis i) (hP i hi), smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- The empty circuit realizes the identity transformation with `0` measurements. -/
theorem realizesOn_nil {n : ℕ} (P : (Fin n → Bool) → Prop) :
    RealizesOn ([] : AdaptiveCircuit n) P (fun _ ↦ 1) id :=
  ⟨0, by simp, fun K hK x _ ↦ by
    simp only [circuitBranches_nil, List.mem_singleton] at hK
    subst hK
    simp⟩

/-- Weakening the precondition domain of `RealizesOn`. -/
theorem RealizesOn.mono {n : ℕ} {C : AdaptiveCircuit n} {P Q : (Fin n → Bool) → Prop}
    {phase : (Fin n → Bool) → ℂ} {F : (Fin n → Bool) → (Fin n → Bool)}
    (hC : RealizesOn C P phase F) (hQP : ∀ x, Q x → P x) :
    RealizesOn C Q phase F := by
  obtain ⟨k, hlen, hket⟩ := hC
  exact ⟨k, hlen, fun K hK x hx ↦ hket K hK x (hQP x hx)⟩

/-- Replacing the phase and permutation functions by extensionally equal ones on `P`. -/
theorem RealizesOn.congr {n : ℕ} {C : AdaptiveCircuit n} {P : (Fin n → Bool) → Prop}
    {phase phase' : (Fin n → Bool) → ℂ} {F F' : (Fin n → Bool) → (Fin n → Bool)}
    (hC : RealizesOn C P phase F) (hph : ∀ x, P x → phase x = phase' x)
    (hF : ∀ x, P x → F x = F' x) :
    RealizesOn C P phase' F' := by
  obtain ⟨k, hlen, hket⟩ := hC
  exact ⟨k, hlen, fun K hK x hx ↦ by rw [hket K hK x hx, hph x hx, hF x hx]⟩

/-- Sequential composition of adaptive circuits composes their deterministic realizations. -/
theorem RealizesOn.append {n : ℕ} {C₁ C₂ : AdaptiveCircuit n}
    {P₁ P₂ : (Fin n → Bool) → Prop}
    {phase₁ phase₂ : (Fin n → Bool) → ℂ} {F₁ F₂ : (Fin n → Bool) → (Fin n → Bool)}
    (h₁ : RealizesOn C₁ P₁ phase₁ F₁) (h₂ : RealizesOn C₂ P₂ phase₂ F₂)
    (hinv : ∀ x, P₁ x → P₂ (F₁ x)) :
    RealizesOn (C₁ ++ C₂) P₁ (fun x ↦ phase₁ x * phase₂ (F₁ x)) (F₂ ∘ F₁) := by
  obtain ⟨k₁, hlen₁, hket₁⟩ := h₁
  obtain ⟨k₂, hlen₂, hket₂⟩ := h₂
  refine ⟨k₁ + k₂, ?_, ?_⟩
  · rw [circuitBranches_append, List.length_flatMap]
    have hmap : ((circuitBranches C₁).map fun K₁ ↦
        ((circuitBranches C₂).map fun K₂ ↦ K₂.comp K₁).length) =
        List.replicate (circuitBranches C₁).length (circuitBranches C₂).length := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [hmap, List.sum_replicate, smul_eq_mul, hlen₁, hlen₂, pow_add]
  · intro K hK x hx
    rw [circuitBranches_append, List.mem_flatMap] at hK
    obtain ⟨K₁, hK₁, hK₂⟩ := hK
    rw [List.mem_map] at hK₂
    obtain ⟨K₂, hK₂, rfl⟩ := hK₂
    rw [LinearMap.comp_apply, hket₁ K₁ hK₁ x hx, map_smul, map_smul,
      hket₂ K₂ hK₂ (F₁ x) (hinv x hx), Function.comp_apply, branchScale_add,
      smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring

/-- Realization of a single `X` gate. -/
theorem realizesOn_x {n : ℕ} (t : Fin n) (P : (Fin n → Bool) → Prop) :
    RealizesOn ([.x t] : AdaptiveCircuit n) P (fun _ ↦ 1) (fun x ↦ Function.update x t (!x t)) := by
  refine ⟨0, by simp [circuitBranches, opBranches], fun K hK x _ ↦ ?_⟩
  simp only [circuitBranches, opBranches, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.append_nil, List.mem_singleton] at hK
  subst hK
  simp [eval_placedX_ket]

/-- Realization of a single `Z` gate. -/
theorem realizesOn_z {n : ℕ} (t : Fin n) (P : (Fin n → Bool) → Prop) :
    RealizesOn ([.z t] : AdaptiveCircuit n) P (fun x ↦ if x t then (-1 : ℂ) else 1) id := by
  refine ⟨0, by simp [circuitBranches, opBranches], fun K hK x _ ↦ ?_⟩
  simp only [circuitBranches, opBranches, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.append_nil, List.mem_singleton] at hK
  subst hK
  simp [eval_placedZ_ket]

/-- Realization of a single `CNOT` gate. -/
theorem realizesOn_cnot {n : ℕ} (c t : Fin n) (hct : c ≠ t) (P : (Fin n → Bool) → Prop) :
    RealizesOn ([.cnot c t hct] : AdaptiveCircuit n) P (fun _ ↦ 1)
      (fun x ↦ Function.update x t (x t ^^ x c)) := by
  refine ⟨0, by simp [circuitBranches, opBranches], fun K hK x _ ↦ ?_⟩
  simp only [circuitBranches, opBranches, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.append_nil, List.mem_singleton] at hK
  subst hK
  simp [eval_placedCNOT_ket]

/-- Realization of a single `CZ` gate. -/
theorem realizesOn_cz {n : ℕ} (c t : Fin n) (hct : c ≠ t) (P : (Fin n → Bool) → Prop) :
    RealizesOn ([.cz c t hct] : AdaptiveCircuit n) P
      (fun x ↦ if x c && x t then (-1 : ℂ) else 1) id := by
  refine ⟨0, by simp [circuitBranches, opBranches], fun K hK x _ ↦ ?_⟩
  simp only [circuitBranches, opBranches, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.append_nil, List.mem_singleton] at hK
  subst hK
  simp [eval_placedCZ_ket]

/-- Realization of a single `Toffoli` gate. -/
theorem realizesOn_toffoli {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) (P : (Fin n → Bool) → Prop) :
    RealizesOn ([.toffoli c₁ c₂ t h₁₂ h₁t h₂t] : AdaptiveCircuit n) P (fun _ ↦ 1)
      (fun x ↦ Function.update x t (x t ^^ (x c₁ && x c₂))) := by
  refine ⟨0, by simp [circuitBranches, opBranches], fun K hK x _ ↦ ?_⟩
  simp only [circuitBranches, opBranches, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.append_nil, List.mem_singleton] at hK
  subst hK
  simp [eval_placedToffoli_ket]

/-! ### Gidney's temporary logical-AND (compute and measurement-based uncompute) -/

/-- Polarity-aware conditional `X` gate: flips wire `w` iff `pol = false`. -/
def condX {n : ℕ} (w : Fin n) (pol : Bool) : AdaptiveCircuit n :=
  if pol then [] else [.x w]

@[simp] theorem toffoliCount_condX {n : ℕ} (w : Fin n) (pol : Bool) :
    toffoliCount (condX w pol) = 0 := by
  cases pol <;> simp [condX]

/-- Realization of `condX w pol`: maps bit `w` to `x w == pol`. -/
theorem realizesOn_condX {n : ℕ} (w : Fin n) (pol : Bool) (P : (Fin n → Bool) → Prop) :
    RealizesOn (condX w pol) P (fun _ ↦ 1)
      (fun x ↦ Function.update x w (x w == pol)) := by
  cases pol
  · refine (realizesOn_x w P).congr (fun _ _ ↦ rfl) (fun x _ ↦ ?_)
    funext i
    by_cases hi : i = w
    · subst hi; simp
    · simp [hi]
  · refine (realizesOn_nil P).congr (fun _ _ ↦ rfl) (fun x _ ↦ ?_)
    funext i
    by_cases hi : i = w
    · subst hi; simp
    · simp [hi]

/-- Temporary logical-AND computation: computes `(x c₁ == p₁) && (x c₂ == p₂)` into clean ancilla
`t` using exactly `1` Toffoli gate and Clifford `X` gates. -/
def computeAnd {n : ℕ} (c₁ : Fin n) (p₁ : Bool) (c₂ : Fin n) (p₂ : Bool) (t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) : AdaptiveCircuit n :=
  condX c₁ p₁ ++ condX c₂ p₂ ++ [.toffoli c₁ c₂ t h₁₂ h₁t h₂t] ++ condX c₂ p₂ ++ condX c₁ p₁

/-- `computeAnd` uses exactly `1` Toffoli gate. -/
@[simp] theorem toffoliCount_computeAnd {n : ℕ} (c₁ : Fin n) (p₁ : Bool) (c₂ : Fin n) (p₂ : Bool)
    (t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    toffoliCount (computeAnd c₁ p₁ c₂ p₂ t h₁₂ h₁t h₂t) = 1 := by
  simp [computeAnd]

/-- Action of `computeAnd`: flips bit `t` by `(x c₁ == p₁) && (x c₂ == p₂)` while restoring
controls `c₁`, `c₂`. -/
theorem realizesOn_computeAnd {n : ℕ} (c₁ : Fin n) (p₁ : Bool) (c₂ : Fin n) (p₂ : Bool)
    (t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) (P : (Fin n → Bool) → Prop) :
    RealizesOn (computeAnd c₁ p₁ c₂ p₂ t h₁₂ h₁t h₂t) P (fun _ ↦ 1)
      (fun x ↦ Function.update x t (x t ^^ ((x c₁ == p₁) && (x c₂ == p₂)))) := by
  unfold computeAnd
  have h1 := realizesOn_condX c₁ p₁ P
  have h2 := h1.append (realizesOn_condX c₂ p₂ fun _ ↦ True) (fun _ _ ↦ trivial)
  have h3 := h2.append (realizesOn_toffoli c₁ c₂ t h₁₂ h₁t h₂t fun _ ↦ True) (fun _ _ ↦ trivial)
  have h4 := h3.append (realizesOn_condX c₂ p₂ fun _ ↦ True) (fun _ _ ↦ trivial)
  have h5 := h4.append (realizesOn_condX c₁ p₁ fun _ ↦ True) (fun _ _ ↦ trivial)
  refine h5.congr (fun _ _ ↦ by simp) (fun x _ ↦ ?_)
  funext i
  simp only [Function.comp_apply, Function.update_apply, h₁₂, h₁₂.symm, h₁t, h₁t.symm,
    h₂t, h₂t.symm, ite_false]
  by_cases hi1 : i = c₁
  · subst hi1
    simp only [ite_true, h₁₂, h₁t, ite_false]
    cases x i <;> cases p₁ <;> rfl
  · by_cases hi2 : i = c₂
    · subst hi2
      simp only [ite_true, h₁₂.symm, h₂t, ite_false]
      cases x i <;> cases p₂ <;> rfl
    · by_cases hit : i = t
      · subst hit
        simp only [ite_true, h₁t.symm, h₂t.symm, ite_false]
      · simp [hi1, hi2, hit]

/-- Gidney's measurement-based uncomputation of `t = c₁ ∧ c₂` using `H`, computational-basis
measurement on `t`, and classically controlled Clifford `(X_t, CZ_{c₁,c₂})` fixup: `0` Toffolis. -/
def uncomputeAndRaw {n : ℕ} (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) : AdaptiveCircuit n :=
  [.h t, .meas t [] [.x t, .cz c₁ c₂ h₁₂]]

/-- `uncomputeAndRaw` uses `0` Toffoli gates. -/
@[simp] theorem toffoliCount_uncomputeAndRaw {n : ℕ} (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) :
    toffoliCount (uncomputeAndRaw c₁ c₂ t h₁₂) = 0 := by
  simp [uncomputeAndRaw]

private theorem circuitBranches_uncomputeAndRaw {n : ℕ} (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) :
    circuitBranches (uncomputeAndRaw c₁ c₂ t h₁₂) =
      [(LinearMap.id.comp (LinearMap.id.comp (projQubit t false))).comp
          (placedH t).eval.toLinearMap,
       (LinearMap.id.comp
          ((((LinearMap.id.comp (placedCZ c₁ c₂ h₁₂).eval.toLinearMap).comp
              (placedX t).eval.toLinearMap).comp (projQubit t true)))).comp
          (placedH t).eval.toLinearMap] := by
  simp [uncomputeAndRaw, circuitBranches, opBranches]

/-- Correctness of Gidney's measurement-based logical-AND uncomputation: on any basis state `|x⟩`
with `x t = (x c₁ && x c₂)`, both measurement outcomes deterministically produce
`|x[t ↦ false]⟩` with uniform amplitude `(√2)⁻¹`. -/
theorem realizesOn_uncomputeAndRaw {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    RealizesOn (uncomputeAndRaw c₁ c₂ t h₁₂) (fun x ↦ x t = (x c₁ && x c₂)) (fun _ ↦ 1)
      (fun x ↦ Function.update x t false) := by
  refine ⟨1, by rw [circuitBranches_uncomputeAndRaw]; rfl, ?_⟩
  intro K hK x hx
  rw [circuitBranches_uncomputeAndRaw, List.mem_cons, List.mem_singleton] at hK
  rcases hK with rfl | rfl
  · change projQubit t false ((placedH t).eval (ket x)) = _
    rw [eval_placedH_ket, map_add, map_smul, map_smul, projQubit_ket, projQubit_ket]
    simp [branchScale_one]
  · change (placedCZ c₁ c₂ h₁₂).eval
      ((placedX t).eval (projQubit t true ((placedH t).eval (ket x)))) = _
    rw [eval_placedH_ket, map_add, map_smul, map_smul, projQubit_ket, projQubit_ket]
    simp only [Function.update_self, Bool.false_eq_true, ite_false, smul_zero, zero_add, ite_true,
      map_smul, eval_placedX_ket, Bool.not_true, Function.update_idem, eval_placedCZ_ket,
      Function.update_of_ne h₁t, Function.update_of_ne h₂t, branchScale_one, one_smul]
    rw [smul_smul, hx]
    cases x c₁ && x c₂ <;> simp

/-- Polarity-aware measurement-based uncomputation of `t = (c₁ == p₁) && (c₂ == p₂)`:
uses `0` Toffoli gates. -/
def uncomputeAnd {n : ℕ} (c₁ : Fin n) (p₁ : Bool) (c₂ : Fin n) (p₂ : Bool) (t : Fin n)
    (h₁₂ : c₁ ≠ c₂) : AdaptiveCircuit n :=
  condX c₁ p₁ ++ condX c₂ p₂ ++ uncomputeAndRaw c₁ c₂ t h₁₂ ++ condX c₂ p₂ ++ condX c₁ p₁

/-- `uncomputeAnd` uses `0` Toffoli gates. -/
@[simp] theorem toffoliCount_uncomputeAnd {n : ℕ} (c₁ : Fin n) (p₁ : Bool) (c₂ : Fin n) (p₂ : Bool)
    (t : Fin n) (h₁₂ : c₁ ≠ c₂) :
    toffoliCount (uncomputeAnd c₁ p₁ c₂ p₂ t h₁₂) = 0 := by
  simp [uncomputeAnd]

/-- Correctness of polarity-aware `uncomputeAnd`: whenever `x t = ((x c₁ == p₁) && (x c₂ == p₂))`,
resets qubit `t` to `false` deterministically across all measurement branches using `0` Toffolis. -/
theorem realizesOn_uncomputeAnd {n : ℕ} (c₁ : Fin n) (p₁ : Bool) (c₂ : Fin n) (p₂ : Bool)
    (t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    RealizesOn (uncomputeAnd c₁ p₁ c₂ p₂ t h₁₂)
      (fun x ↦ x t = ((x c₁ == p₁) && (x c₂ == p₂))) (fun _ ↦ 1)
      (fun x ↦ Function.update x t false) := by
  unfold uncomputeAnd
  have h1 := realizesOn_condX c₁ p₁ (fun x ↦ x t = ((x c₁ == p₁) && (x c₂ == p₂)))
  have h2 := h1.append (realizesOn_condX c₂ p₂ fun _ ↦ True) (fun _ _ ↦ trivial)
  have h3 := h2.append (realizesOn_uncomputeAndRaw c₁ c₂ t h₁₂ h₁t h₂t) (fun x hx ↦ by
    simp only [Function.comp_apply, Function.update_apply, h₁₂, h₁₂.symm, h₁t.symm,
      h₂t.symm, ite_false, ite_true]
    exact hx)
  have h4 := h3.append (realizesOn_condX c₂ p₂ fun _ ↦ True) (fun _ _ ↦ trivial)
  have h5 := h4.append (realizesOn_condX c₁ p₁ fun _ ↦ True) (fun _ _ ↦ trivial)
  refine h5.congr (fun _ _ ↦ by simp) (fun x _ ↦ ?_)
  funext i
  simp only [Function.comp_apply, Function.update_apply, h₁₂, h₁₂.symm, h₁t, h₂t, ite_false]
  by_cases hi1 : i = c₁
  · subst hi1
    simp only [ite_true, h₁₂, h₁t, ite_false]
    cases x i <;> cases p₁ <;> rfl
  · by_cases hi2 : i = c₂
    · subst hi2
      simp only [ite_true, h₁₂.symm, h₂t, ite_false]
      cases x i <;> cases p₂ <;> rfl
    · by_cases hit : i = t
      · subst hit
        simp only [ite_true, h₁t.symm, h₂t.symm, ite_false]
      · simp [hi1, hi2, hit]

end Papers.arxiv_2605_20334
