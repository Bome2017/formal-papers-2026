module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasad Nimantha Madusanka Ukwatta Hewage,
   Midhun Chakkravarthy, Ruvan Kumara Abeysekara, "Mitigating Barren Plateaus in Variational
   Quantum Circuits through PDE-Constrained Loss Functions", arXiv:2604.09957,
   https://arxiv.org/abs/2604.09957. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variational Quantum Circuit Ansätze, Gate Counts, and Parameter-Shift Rule

This module formalizes the parameterized quantum circuits, hardware-efficient and
physics-structured ansätze, Pauli-$Z$ expectation values, gate counts, and the
parameter-shift rule from Sections 2 and 4 of arXiv:2604.09957 (*Mitigating Barren
Plateaus in Variational Quantum Circuits through PDE-Constrained Loss Functions*).

## Main definitions

* `Papers.arxiv_2604_09957.gateRY`, `gateRZ`: single-qubit Pauli-$Y$ and Pauli-$Z$
  rotation gates in `Cslib.Quantum.Gate 1`.
* `Papers.arxiv_2604_09957.nnEntanglingLayer`, `allToAllEntanglingLayer`:
  nearest-neighbor CNOT chain `W_nn` (Eq. `eq:hea`, `eq:phys_ansatz`) and all-to-all
  CNOT entangling layer.
* `Papers.arxiv_2604_09957.physAnsatzCircuit`, `physAnsatzCircuitOrder`,
  `allToAllAnsatzCircuit`: the hardware-efficient / physics-structured ansatz circuits
  in matrix-multiplication order (`R_Z` then `R_Y` then `W`) and circuit order (`R_Y`
  then `R_Z` then `W`).
* `Papers.arxiv_2604_09957.pqcState`, `expectationVal`, `pauliZMatrix`,
  `pauliZExpect`, `pauliZVector`: state preparation `U(φ)|0⟩^{⊗ n}` (Eq. `eq:pqc_state`),
  observable expectation `⟨ψ|O|ψ⟩` (Eq. `eq:cost`), and single-qubit Pauli-$Z$
  measurement outputs `f_k(φ) = ⟨ψ(φ)|σ_Z^{(k)}|ψ(φ)⟩` (Eq. `eq:output`).

## Main results

* `Papers.arxiv_2604_09957.physAnsatzCircuit_length`,
  `allToAllAnsatzCircuit_length`: Section 4 gate counts `L (3n - 1)` and
  `L (n(n - 1)/2 + 2n)`.
* `Papers.arxiv_2604_09957.hasDerivAt_expectationVal_paramShift_ry`,
  `hasDerivAt_expectationVal_paramShift_rz`,
  `hasDerivAt_expectationVal_physAnsatz_paramShift`: Eq. `eq:param_shift` (parameter-shift
  rule for observables on the parameterized ansatz).
-/

public section

namespace Papers.arxiv_2604_09957

open Cslib.Quantum Matrix Finset
open scoped ComplexConjugate

/-! ### Single-qubit rotation gates `R_Y(θ)` and `R_Z(θ)` -/

/-- Matrix of the single-qubit Pauli-`Y` rotation `R_Y(θ) = exp(-i θ Y / 2)`. -/
noncomputable def ryMatrix (θ : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun y x ↦
    if y 0 = false then
      if x 0 = false then (Real.cos (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)
    else
      if x 0 = false then (Real.sin (θ / 2) : ℂ) else (Real.cos (θ / 2) : ℂ)

private lemma ryMatrix_mem_unitaryGroup (θ : ℝ) :
    ryMatrix θ ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      ∀ f : (Fin 1 → Bool) → ℂ,
        ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ true) + f (fun _ ↦ false) := fun f ↦ by
    let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
    rw [← Fintype.sum_equiv e (fun b ↦ f (fun _ ↦ b)) f (fun _ ↦ rfl), Fintype.sum_bool]
  rw [hsum]
  have heq : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  rw [if_congr heq rfl rfl]
  have htrig : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp only [ryMatrix, Matrix.of_apply, Matrix.star_apply, hy, hx,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Complex.star_def, map_neg, Complex.conj_ofReal]
  · linear_combination htrig
  · ring
  · ring
  · linear_combination htrig

/-- Single-qubit Pauli-`Y` rotation gate `R_Y(θ) = exp(-i θ Y / 2)` as a `Cslib.Quantum.Gate 1`. -/
noncomputable def gateRY (θ : ℝ) : Gate 1 :=
  ⟨ryMatrix θ, ryMatrix_mem_unitaryGroup θ⟩

@[simp]
theorem gateRY_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRY θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = false then
        if x 0 = false then (Real.cos (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)
      else
        if x 0 = false then (Real.sin (θ / 2) : ℂ) else (Real.cos (θ / 2) : ℂ) := by
  rfl

/-- Matrix of the single-qubit Pauli-`Z` rotation `R_Z(θ) = exp(-i θ Z / 2)`. -/
noncomputable def rzMatrix (θ : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun y x ↦
    if y 0 = x 0 then
      if y 0 then Complex.exp (Complex.I * (θ / 2 : ℝ))
      else Complex.exp (-Complex.I * (θ / 2 : ℝ))
    else 0

private lemma rzMatrix_mem_unitaryGroup (θ : ℝ) :
    rzMatrix θ ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      ∀ f : (Fin 1 → Bool) → ℂ,
        ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ true) + f (fun _ ↦ false) := fun f ↦ by
    let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
    rw [← Fintype.sum_equiv e (fun b ↦ f (fun _ ↦ b)) f (fun _ ↦ rfl), Fintype.sum_bool]
  rw [hsum]
  have heq : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  rw [if_congr heq rfl rfl]
  have hexp_pos :
      Complex.exp (Complex.I * (θ / 2 : ℝ)) *
          star (Complex.exp (Complex.I * (θ / 2 : ℝ))) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    simp
  have hexp_neg :
      Complex.exp (-Complex.I * (θ / 2 : ℝ)) *
          star (Complex.exp (-Complex.I * (θ / 2 : ℝ))) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.exp_add]
    simp
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp only [rzMatrix, Matrix.of_apply, Matrix.star_apply, hy, hx,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
      star_zero, hexp_pos, hexp_neg]

/-- Single-qubit Pauli-`Z` rotation gate `R_Z(θ) = exp(-i θ Z / 2)` as a `Cslib.Quantum.Gate 1`. -/
noncomputable def gateRZ (θ : ℝ) : Gate 1 :=
  ⟨rzMatrix θ, rzMatrix_mem_unitaryGroup θ⟩

@[simp]
theorem gateRZ_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRZ θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if y 0 then Complex.exp (Complex.I * (θ / 2 : ℝ))
        else Complex.exp (-Complex.I * (θ / 2 : ℝ))
      else 0 := by
  rfl

/-- `R_Z(θ)` in trigonometric form `cos(θ/2) I - i sin(θ/2) Z`. -/
theorem gateRZ_apply_trig (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRZ θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        (Real.cos (θ / 2) : ℂ) +
          (if y 0 then 1 else -1) * Complex.I * (Real.sin (θ / 2) : ℂ)
      else 0 := by
  simp only [gateRZ_apply]
  split_ifs with h1 h2
  · rw [mul_comm Complex.I, Complex.exp_mul_I]
    push_cast
    ring
  · have : -Complex.I * ((θ / 2 : ℝ) : ℂ) = (((-(θ / 2) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  · rfl

/-! ### Wire embeddings and placed gates -/

/-- Single-qubit wire embedding placing a 1-qubit gate on qubit `k`. -/
def wireOne {n : ℕ} (k : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ k, fun _ _ _ ↦ Subsingleton.elim _ _⟩

@[simp]
theorem wireOne_apply {n : ℕ} (k : Fin n) (i : Fin 1) : wireOne k i = k := by rfl

/-- Two-qubit wire embedding placing a 2-qubit gate on distinct qubits `(c, t)`. -/
def wireTwo {n : ℕ} {c t : Fin n} (h : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then c else t, by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h
    · exact absurd hij.symm h
    · rfl⟩

@[simp]
theorem wireTwo_zero {n : ℕ} {c t : Fin n} (h : c ≠ t) : wireTwo h 0 = c := by rfl

@[simp]
theorem wireTwo_one {n : ℕ} {c t : Fin n} (h : c ≠ t) : wireTwo h 1 = t := by rfl

/-- Placed `R_Y(θ)` gate on qubit `k`. -/
noncomputable def placeRY {n : ℕ} (k : Fin n) (θ : ℝ) : PlacedGate n :=
  ⟨1, gateRY θ, wireOne k⟩

/-- Placed `R_Z(θ)` gate on qubit `k`. -/
noncomputable def placeRZ {n : ℕ} (k : Fin n) (θ : ℝ) : PlacedGate n :=
  ⟨1, gateRZ θ, wireOne k⟩

/-- Placed `CNOT` gate with control `c` and target `t`. -/
noncomputable def placeCNOT {n : ℕ} {c t : Fin n} (h : c ≠ t) : PlacedGate n :=
  ⟨2, Gate.cnot, wireTwo h⟩

/-- Matrix entry characterization of a placed `R_Y(θ)` gate on qubit `k`. -/
theorem placeRY_matrix_apply {n : ℕ} (k : Fin n) (θ : ℝ) (y x : Fin n → Bool) :
    ((placeRY k θ).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ j, j ≠ k → y j = x j then
        (gateRY θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y k) (fun _ ↦ x k)
      else 0 := by
  rw [PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i : Fin 1, wireOne k i = j) → y j = x j then
      (gateRY θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (y ∘ wireOne k) (x ∘ wireOne k)
      else 0) = _
  have hiff :
      (∀ j, (¬∃ i : Fin 1, wireOne k i = j) → y j = x j) ↔ ∀ j, j ≠ k → y j = x j := by
    constructor
    · intro h j hj; exact h j (by rintro ⟨i, hi⟩; exact hj hi.symm)
    · intro h j hj; exact h j (fun heq ↦ hj ⟨0, heq.symm⟩)
  rw [if_congr hiff rfl rfl]
  simp only [Function.comp_def, wireOne_apply]

/-- Matrix entry characterization of a placed `R_Z(θ)` gate on qubit `k`. -/
theorem placeRZ_matrix_apply {n : ℕ} (k : Fin n) (θ : ℝ) (y x : Fin n → Bool) :
    ((placeRZ k θ).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ j, j ≠ k → y j = x j then
        (gateRZ θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y k) (fun _ ↦ x k)
      else 0 := by
  rw [PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i : Fin 1, wireOne k i = j) → y j = x j then
      (gateRZ θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (y ∘ wireOne k) (x ∘ wireOne k)
      else 0) = _
  have hiff :
      (∀ j, (¬∃ i : Fin 1, wireOne k i = j) → y j = x j) ↔ ∀ j, j ≠ k → y j = x j := by
    constructor
    · intro h j hj; exact h j (by rintro ⟨i, hi⟩; exact hj hi.symm)
    · intro h j hj; exact h j (fun heq ↦ hj ⟨0, heq.symm⟩)
  rw [if_congr hiff rfl rfl]
  simp only [Function.comp_def, wireOne_apply]

/-- Action of a placed `CNOT` gate on a computational basis state `|x⟩`. -/
theorem placeCNOT_eval_ket {n : ℕ} {c t : Fin n} (h : c ≠ t) (x : Fin n → Bool) :
    (placeCNOT h).eval (ket x) = ket (Function.update x t (x t ^^ x c)) := by
  let cnotInv : Function.Involutive (fun z : Fin 2 → Bool ↦ Function.update z 1 (z 1 ^^ z 0)) :=
    fun z ↦ by funext i; fin_cases i <;> simp
  have heq : placeCNOT h =
      PlacedGate.mk 2 (Gate.ofPerm (cnotInv.toPerm _)) (wireTwo h) := rfl
  rw [heq, PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hjc : j = c
  · have h0 : j = wireTwo h 0 := hjc
    rw [h0, splitEquiv_symm_apply_wire]
    simp [wireTwo_zero, Function.update_of_ne h]
  · by_cases hjt : j = t
    · have h1 : j = wireTwo h 1 := hjt
      rw [h1, splitEquiv_symm_apply_wire]
      simp [wireTwo_one, wireTwo_zero]
    · have hnot : ¬∃ i : Fin 2, wireTwo h i = j := by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hjc hi.symm
        · exact hjt hi.symm
      rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd]
      simp [Function.update_of_ne hjt]

/-- Action of a placed `CNOT` gate on any state `ψ`: reads the amplitude at the XOR-updated
bitstring. -/
theorem placeCNOT_eval_apply {n : ℕ} {c t : Fin n} (h : c ≠ t)
    (ψ : Qubits n) (y : Fin n → Bool) :
    ((placeCNOT h).eval ψ).ofLp y = ψ.ofLp (Function.update y t (y t ^^ y c)) := by
  refine PlacedGate.eval_apply_of_involutive (placeCNOT h)
    (f := fun x ↦ Function.update x t (x t ^^ x c)) ?_ (placeCNOT_eval_ket h) ψ y
  intro x
  funext j
  by_cases hjt : j = t
  · subst hjt; simp [Function.update_of_ne h]
  · simp [Function.update_of_ne hjt]

/-! ### Entangling layers and parameterized ansatz circuits -/

/-- Nearest-neighbor CNOT entangling layer `W_nn = ∏_{k=1}^{n-1} CNOT_{k, k+1}`
(Eq. `eq:hea` and Eq. `eq:phys_ansatz`), applied sequentially from `(0, 1)` to `(n-2, n-1)`. -/
noncomputable def nnEntanglingLayer (n : ℕ) : Circuit n :=
  (List.finRange (n - 1)).map fun k ↦
    placeCNOT (c := ⟨k.1, by omega⟩) (t := ⟨k.1 + 1, by omega⟩) (by
      intro h; have := congrArg Fin.val h; dsimp at this; omega)

/-- Length of the nearest-neighbor CNOT layer: `n - 1` gates. -/
@[simp]
theorem nnEntanglingLayer_length (n : ℕ) : (nnEntanglingLayer n).length = n - 1 := by
  simp [nnEntanglingLayer]

/-- All-to-all CNOT entangling layer consisting of `CNOT_{i, j}` for all `0 ≤ i < j < n`. -/
noncomputable def allToAllEntanglingLayer (n : ℕ) : Circuit n :=
  (List.finRange n).flatMap fun i ↦
    (List.finRange (n - (i.1 + 1))).map fun d ↦
      placeCNOT (c := i) (t := ⟨i.1 + 1 + d.1, by omega⟩) (by
        intro h; have := congrArg Fin.val h; dsimp at this; omega)

private lemma list_sum_map_sub_succ (n : ℕ) :
    ((List.finRange n).map fun i : Fin n ↦ n - (i.1 + 1)).sum = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.val_zero, Nat.add_sub_cancel,
      List.map_map]
    have hcomp :
        (fun x : Fin m ↦ m + 1 - ((Fin.succ x).1 + 1)) = fun x : Fin m ↦ m - (x.1 + 1) := by
      funext x
      simp only [Fin.val_succ]
      omega
    change m + ((List.finRange m).map (fun x : Fin m ↦ m + 1 - ((Fin.succ x).1 + 1))).sum = _
    rw [hcomp, ih]
    cases m with
    | zero => simp
    | succ k =>
      have h1 : (k + 1) + (k + 1) * k / 2 = ((k + 1) * k + 2 * (k + 1)) / 2 := by omega
      have h2 : (k + 1) * k + 2 * (k + 1) = (k + 2) * (k + 1) := by ring
      simpa [Nat.add_sub_cancel] using h1.trans (by rw [h2])

/-- Length of the all-to-all CNOT layer: `n (n - 1) / 2` gates. -/
@[simp]
theorem allToAllEntanglingLayer_length (n : ℕ) :
    (allToAllEntanglingLayer n).length = n * (n - 1) / 2 := by
  simp only [allToAllEntanglingLayer, List.length_flatMap, List.length_map, List.length_finRange]
  exact list_sum_map_sub_succ n

/-- Parameter index for the `R_Y` rotation on qubit `k` in layer `ℓ` (`0 ≤ ℓ < L`, `0 ≤ k < n`). -/
def ryIdx (n L : ℕ) (ℓ : Fin L) (k : Fin n) : Fin (2 * n * L) :=
  ⟨ℓ.1 * (2 * n) + k.1, by
    have h1 : (ℓ.1 + 1) * (2 * n) ≤ L * (2 * n) := Nat.mul_le_mul_right (2 * n) ℓ.2
    have h2 : (ℓ.1 + 1) * (2 * n) = ℓ.1 * (2 * n) + 2 * n := by ring
    have h3 : L * (2 * n) = 2 * n * L := by ring
    omega⟩

/-- Parameter index for the `R_Z` rotation on qubit `k` in layer `ℓ` (`0 ≤ ℓ < L`, `0 ≤ k < n`). -/
def rzIdx (n L : ℕ) (ℓ : Fin L) (k : Fin n) : Fin (2 * n * L) :=
  ⟨ℓ.1 * (2 * n) + n + k.1, by
    have h1 : (ℓ.1 + 1) * (2 * n) ≤ L * (2 * n) := Nat.mul_le_mul_right (2 * n) ℓ.2
    have h2 : (ℓ.1 + 1) * (2 * n) = ℓ.1 * (2 * n) + 2 * n := by ring
    have h3 : L * (2 * n) = 2 * n * L := by ring
    omega⟩

/-- Distinct `R_Y` indices are never equal to `R_Z` indices. -/
theorem ryIdx_ne_rzIdx (n L : ℕ) (ℓ₁ : Fin L) (k₁ : Fin n) (ℓ₂ : Fin L) (k₂ : Fin n) :
    ryIdx n L ℓ₁ k₁ ≠ rzIdx n L ℓ₂ k₂ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [ryIdx, rzIdx] at hv
  by_cases hℓ : ℓ₁.1 = ℓ₂.1
  · rw [hℓ] at hv; omega
  · rcases lt_or_gt_of_ne hℓ with hlt | hgt
    · have h1 : (ℓ₁.1 + 1) * (2 * n) ≤ ℓ₂.1 * (2 * n) := Nat.mul_le_mul_right (2 * n) hlt
      have h2 : (ℓ₁.1 + 1) * (2 * n) = ℓ₁.1 * (2 * n) + 2 * n := by ring
      omega
    · have h1 : (ℓ₂.1 + 1) * (2 * n) ≤ ℓ₁.1 * (2 * n) := Nat.mul_le_mul_right (2 * n) hgt
      have h2 : (ℓ₂.1 + 1) * (2 * n) = ℓ₂.1 * (2 * n) + 2 * n := by ring
      omega

/-- Injectivity of `ryIdx` in both layer and qubit index. -/
theorem ryIdx_eq_iff {n L : ℕ} {ℓ₁ ℓ₂ : Fin L} {k₁ k₂ : Fin n} :
    ryIdx n L ℓ₁ k₁ = ryIdx n L ℓ₂ k₂ ↔ ℓ₁ = ℓ₂ ∧ k₁ = k₂ := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [ryIdx] at hv
    have hℓ : ℓ₁.1 = ℓ₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (ℓ₁.1 + 1) * (2 * n) ≤ ℓ₂.1 * (2 * n) := Nat.mul_le_mul_right (2 * n) hlt
        have h2 : (ℓ₁.1 + 1) * (2 * n) = ℓ₁.1 * (2 * n) + 2 * n := by ring
        omega
      · have h1 : (ℓ₂.1 + 1) * (2 * n) ≤ ℓ₁.1 * (2 * n) := Nat.mul_le_mul_right (2 * n) hgt
        have h2 : (ℓ₂.1 + 1) * (2 * n) = ℓ₂.1 * (2 * n) + 2 * n := by ring
        omega
    have hk : k₁.1 = k₂.1 := by rw [hℓ] at hv; omega
    exact ⟨Fin.ext hℓ, Fin.ext hk⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Injectivity of `rzIdx` in both layer and qubit index. -/
theorem rzIdx_eq_iff {n L : ℕ} {ℓ₁ ℓ₂ : Fin L} {k₁ k₂ : Fin n} :
    rzIdx n L ℓ₁ k₁ = rzIdx n L ℓ₂ k₂ ↔ ℓ₁ = ℓ₂ ∧ k₁ = k₂ := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [rzIdx] at hv
    have hℓ : ℓ₁.1 = ℓ₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (ℓ₁.1 + 1) * (2 * n) ≤ ℓ₂.1 * (2 * n) := Nat.mul_le_mul_right (2 * n) hlt
        have h2 : (ℓ₁.1 + 1) * (2 * n) = ℓ₁.1 * (2 * n) + 2 * n := by ring
        omega
      · have h1 : (ℓ₂.1 + 1) * (2 * n) ≤ ℓ₁.1 * (2 * n) := Nat.mul_le_mul_right (2 * n) hgt
        have h2 : (ℓ₂.1 + 1) * (2 * n) = ℓ₂.1 * (2 * n) + 2 * n := by ring
        omega
    have hk : k₁.1 = k₂.1 := by rw [hℓ] at hv; omega
    exact ⟨Fin.ext hℓ, Fin.ext hk⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Every parameter index `j : Fin (2 * n * L)` is either an `R_Y` index or an `R_Z` index. -/
theorem exists_ryIdx_or_rzIdx {n L : ℕ} (j : Fin (2 * n * L)) :
    (∃ ℓ : Fin L, ∃ k : Fin n, j = ryIdx n L ℓ k) ∨
      (∃ ℓ : Fin L, ∃ k : Fin n, j = rzIdx n L ℓ k) := by
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    exact Nat.not_lt_zero j.1 (by simpa using j.2)
  have h2n : 0 < 2 * n := by omega
  let q := j.1 / (2 * n)
  let r := j.1 % (2 * n)
  have hq : q < L := by
    have hmul : 2 * n * L = L * (2 * n) := by ring
    have hj : j.1 < L * (2 * n) := hmul ▸ j.2
    exact (Nat.div_lt_iff_lt_mul h2n).mpr hj
  have hdiv : q * (2 * n) + r = j.1 := by
    simpa [q, r, Nat.mul_comm] using Nat.div_add_mod j.1 (2 * n)
  have hr : r < 2 * n := Nat.mod_lt j.1 h2n
  by_cases hlt : r < n
  · left
    refine ⟨⟨q, hq⟩, ⟨r, hlt⟩, Fin.ext ?_⟩
    simp [ryIdx, hdiv]
  · right
    refine ⟨⟨q, hq⟩, ⟨r - n, by omega⟩, Fin.ext ?_⟩
    simp only [rzIdx]
    omega

/-- Layer of single-qubit `R_Z` gates across all `n` qubits. -/
noncomputable def rzLayer (n : ℕ) (θ : Fin n → ℝ) : Circuit n :=
  (List.finRange n).map fun k ↦ placeRZ k (θ k)

/-- Layer of single-qubit `R_Y` gates across all `n` qubits. -/
noncomputable def ryLayer (n : ℕ) (θ : Fin n → ℝ) : Circuit n :=
  (List.finRange n).map fun k ↦ placeRY k (θ k)

@[simp]
theorem rzLayer_length (n : ℕ) (θ : Fin n → ℝ) : (rzLayer n θ).length = n := by
  simp [rzLayer]

@[simp]
theorem ryLayer_length (n : ℕ) (θ : Fin n → ℝ) : (ryLayer n θ).length = n := by
  simp [ryLayer]

/-- One layer of the physics-structured ansatz (Eq. `eq:hea`, `eq:phys_ansatz`) in
matrix-multiplication order: `R_Z` first, then `R_Y`, then nearest-neighbor CNOTs `W_nn`. -/
noncomputable def physAnsatzLayer (n L : ℕ) (φ : Fin (2 * n * L) → ℝ) (ℓ : Fin L) : Circuit n :=
  rzLayer n (fun k ↦ φ (rzIdx n L ℓ k)) ++
    ryLayer n (fun k ↦ φ (ryIdx n L ℓ k)) ++
    nnEntanglingLayer n

/-- Physics-structured ansatz circuit `U_phys(φ)` (Eq. `eq:phys_ansatz`) in
matrix-multiplication order (`R_Y(φ_k^{(ℓ)}) R_Z(φ_{k+n}^{(ℓ)})` followed by `W_nn`). -/
noncomputable def physAnsatzCircuit (n L : ℕ) (φ : Fin (2 * n * L) → ℝ) : Circuit n :=
  (List.finRange L).flatMap (physAnsatzLayer n L φ)

/-- One layer of the physics-structured ansatz in circuit order: `R_Y` first, then `R_Z`,
then nearest-neighbor CNOTs `W_nn`. -/
noncomputable def physAnsatzLayerCircuitOrder (n L : ℕ) (φ : Fin (2 * n * L) → ℝ)
    (ℓ : Fin L) : Circuit n :=
  ryLayer n (fun k ↦ φ (ryIdx n L ℓ k)) ++
    rzLayer n (fun k ↦ φ (rzIdx n L ℓ k)) ++
    nnEntanglingLayer n

/-- Physics-structured ansatz circuit in circuit order (`R_Y` then `R_Z` then `W_nn`). -/
noncomputable def physAnsatzCircuitOrder (n L : ℕ) (φ : Fin (2 * n * L) → ℝ) : Circuit n :=
  (List.finRange L).flatMap (physAnsatzLayerCircuitOrder n L φ)

/-- One layer of the all-to-all ansatz: `R_Z`, then `R_Y`, then all-to-all CNOTs. -/
noncomputable def allToAllAnsatzLayer (n L : ℕ) (φ : Fin (2 * n * L) → ℝ)
    (ℓ : Fin L) : Circuit n :=
  rzLayer n (fun k ↦ φ (rzIdx n L ℓ k)) ++
    ryLayer n (fun k ↦ φ (ryIdx n L ℓ k)) ++
    allToAllEntanglingLayer n

/-- All-to-all entangling hardware-efficient ansatz circuit. -/
noncomputable def allToAllAnsatzCircuit (n L : ℕ) (φ : Fin (2 * n * L) → ℝ) : Circuit n :=
  (List.finRange L).flatMap (allToAllAnsatzLayer n L φ)

/-! ### Section 4 Gate Counts (`main.tex:230`) -/

/-- Section 4 gate count (item 3, `main.tex:230`): for `n ≥ 1`, the physics-structured
nearest-neighbor ansatz has `L * (3 * n - 1)` gates. -/
theorem physAnsatzCircuit_length {n : ℕ} (hn : 1 ≤ n) (L : ℕ) (φ : Fin (2 * n * L) → ℝ) :
    (physAnsatzCircuit n L φ).length = L * (3 * n - 1) := by
  simp only [physAnsatzCircuit, List.length_flatMap, physAnsatzLayer, List.length_append,
    rzLayer_length, ryLayer_length, nnEntanglingLayer_length]
  have h1 : n + n + (n - 1) = 3 * n - 1 := by omega
  simp [h1]

/-- Section 4 gate count (circuit-order variant): `(physAnsatzCircuitOrder n L φ).length =
L * (3 * n - 1)` for `n ≥ 1`. -/
theorem physAnsatzCircuitOrder_length {n : ℕ} (hn : 1 ≤ n) (L : ℕ) (φ : Fin (2 * n * L) → ℝ) :
    (physAnsatzCircuitOrder n L φ).length = L * (3 * n - 1) := by
  simp only [physAnsatzCircuitOrder, List.length_flatMap, physAnsatzLayerCircuitOrder,
    List.length_append, rzLayer_length, ryLayer_length, nnEntanglingLayer_length]
  have h1 : n + n + (n - 1) = 3 * n - 1 := by omega
  simp [h1]

/-- Section 4 gate count (item 3, `main.tex:230`): the all-to-all entangling ansatz has
`L * (n * (n - 1) / 2 + 2 * n)` gates. -/
theorem allToAllAnsatzCircuit_length (n L : ℕ) (φ : Fin (2 * n * L) → ℝ) :
    (allToAllAnsatzCircuit n L φ).length = L * (n * (n - 1) / 2 + 2 * n) := by
  simp only [allToAllAnsatzCircuit, List.length_flatMap, allToAllAnsatzLayer,
    List.length_append, rzLayer_length, ryLayer_length, allToAllEntanglingLayer_length]
  have h1 : n + n + n * (n - 1) / 2 = n * (n - 1) / 2 + 2 * n := by ring
  simp [h1]

/-- The nearest-neighbor physics-structured ansatz uses no more gates than the all-to-all
ansatz for `n ≥ 1`. -/
theorem physAnsatz_length_le_allToAll {n : ℕ} (hn : 1 ≤ n) (L : ℕ) (φ : Fin (2 * n * L) → ℝ) :
    (physAnsatzCircuit n L φ).length ≤ (allToAllAnsatzCircuit n L φ).length := by
  rw [physAnsatzCircuit_length hn, allToAllAnsatzCircuit_length]
  apply Nat.mul_le_mul_left
  have hdiv : n - 1 ≤ n * (n - 1) / 2 := by
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have hmul : (k + 1) * 2 ≤ (k + 2) * (k + 1) := by nlinarith
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr hmul
  omega

/-- Strict gate-count advantage of the nearest-neighbor ansatz for `n ≥ 3` and `L ≥ 1`. -/
theorem physAnsatz_length_lt_allToAll {n L : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ L)
    (φ : Fin (2 * n * L) → ℝ) :
    (physAnsatzCircuit n L φ).length < (allToAllAnsatzCircuit n L φ).length := by
  rw [physAnsatzCircuit_length (by omega), allToAllAnsatzCircuit_length]
  apply Nat.mul_lt_mul_of_pos_left _ (by omega)
  have hdiv : n - 1 < n * (n - 1) / 2 := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hmul : (m + 1) * 2 ≤ (m + 1) * m := by nlinarith
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self m)
        ((Nat.le_div_iff_mul_le (by norm_num)).mpr hmul)
  omega

/-! ### Prepared state, observable expectations, and Pauli-`Z` outputs -/

/-- State prepared by a parameterized quantum circuit on `|0⟩^{⊗ n}` (Eq. `eq:pqc_state`). -/
noncomputable def pqcState {n : ℕ} (C : Circuit n) : Qubits n :=
  C.run (fun _ ↦ false)

@[simp]
theorem norm_pqcState {n : ℕ} (C : Circuit n) : ‖pqcState C‖ = 1 :=
  Circuit.norm_run C (fun _ ↦ false)

/-- State prepared by a concatenated circuit `C₁ ++ C₂`. -/
theorem pqcState_append {n : ℕ} (C₁ C₂ : Circuit n) :
    pqcState (C₁ ++ C₂) = C₂.eval (pqcState C₁) :=
  Circuit.eval_append C₁ C₂ (ket (fun _ ↦ false))

/-- State prepared by the empty circuit is `|0⟩^{⊗ n}`. -/
@[simp]
theorem pqcState_nil {n : ℕ} : pqcState ([] : Circuit n) = ket (fun _ ↦ false) :=
  Circuit.eval_nil (ket (fun _ ↦ false))

/-- `pqcState C` is `C.eval |0⟩^{⊗ n}`. -/
theorem pqcState_eq_eval {n : ℕ} (C : Circuit n) :
    pqcState C = C.eval (ket (fun _ ↦ false)) := by
  rfl

/-- Every gate in `nnEntanglingLayer n` is a nearest-neighbor `placeCNOT`. -/
theorem mem_nnEntanglingLayer_is_cnot {n : ℕ} {g : PlacedGate n}
    (hg : g ∈ nnEntanglingLayer n) :
    ∃ (c t : Fin n) (h : c ≠ t), g = placeCNOT h := by
  simp only [nnEntanglingLayer, List.mem_map] at hg
  rcases hg with ⟨m, _, rfl⟩
  exact ⟨⟨m.1, by omega⟩, ⟨m.1 + 1, by omega⟩, _, rfl⟩

/-- Explicit sequential form of `nnEntanglingLayer n`. -/
theorem nnEntanglingLayer_eq_map (n : ℕ) :
    nnEntanglingLayer n = (List.finRange (n - 1)).map fun k ↦
      placeCNOT (c := ⟨k.1, by omega⟩) (t := ⟨k.1 + 1, by omega⟩) (by
        intro h; have := congrArg Fin.val h; dsimp at this; omega) := by
  rfl

/-- Explicit gate-list form of `rzLayer n θ`. -/
theorem rzLayer_eq_map (n : ℕ) (θ : Fin n → ℝ) :
    rzLayer n θ = (List.finRange n).map fun k ↦ placeRZ k (θ k) := by
  rfl

/-- Explicit gate-list form of `ryLayer n θ`. -/
theorem ryLayer_eq_map (n : ℕ) (θ : Fin n → ℝ) :
    ryLayer n θ = (List.finRange n).map fun k ↦ placeRY k (θ k) := by
  rfl

/-- Depth-1 expansion of `physAnsatzCircuit`. -/
theorem physAnsatzCircuit_depthOne (n : ℕ) (φ : Fin (2 * n * 1) → ℝ) :
    physAnsatzCircuit n 1 φ =
      rzLayer n (fun m ↦ φ (rzIdx n 1 0 m)) ++
        ryLayer n (fun m ↦ φ (ryIdx n 1 0 m)) ++
        nnEntanglingLayer n := by
  have hfr : List.finRange 1 = [0] := by simp [List.finRange_succ]
  simp [physAnsatzCircuit, hfr, physAnsatzLayer]

/-- Depth-1 expansion of `physAnsatzCircuitOrder`. -/
theorem physAnsatzCircuitOrder_depthOne (n : ℕ) (φ : Fin (2 * n * 1) → ℝ) :
    physAnsatzCircuitOrder n 1 φ =
      ryLayer n (fun m ↦ φ (ryIdx n 1 0 m)) ++
        rzLayer n (fun m ↦ φ (rzIdx n 1 0 m)) ++
        nnEntanglingLayer n := by
  have hfr : List.finRange 1 = [0] := by simp [List.finRange_succ]
  simp [physAnsatzCircuitOrder, hfr, physAnsatzLayerCircuitOrder]

/-- Factoring the first-layer `R_Z` sublayer out of `physAnsatzCircuit n L` when updating a
first-layer `R_Z` angle. -/
theorem physAnsatzCircuit_split_first_rz {n L : ℕ} (hL : 0 < L)
    (φ : Fin (2 * n * L) → ℝ) (k : Fin n) :
    ∃ tail : Circuit n, ∀ t : ℝ,
      physAnsatzCircuit n L (Function.update φ (rzIdx n L ⟨0, hL⟩ k) t) =
        rzLayer n (fun m ↦ Function.update φ (rzIdx n L ⟨0, hL⟩ k) t (rzIdx n L ⟨0, hL⟩ m)) ++
          tail := by
  have hfinRange : List.finRange L = ⟨0, hL⟩ :: (List.finRange L).tail := by
    cases L with
    | zero => omega
    | succ m => simp [List.finRange_succ]
  refine ⟨ryLayer n (fun m ↦ φ (ryIdx n L ⟨0, hL⟩ m)) ++ nnEntanglingLayer n ++
      ((List.finRange L).tail).flatMap (physAnsatzLayer n L φ), fun t ↦ ?_⟩
  let φ' := Function.update φ (rzIdx n L ⟨0, hL⟩ k) t
  have hflat : ((List.finRange L).tail).flatMap (physAnsatzLayer n L φ') =
      ((List.finRange L).tail).flatMap (physAnsatzLayer n L φ) := by
    refine List.flatMap_congr fun ℓ hℓ ↦ ?_
    have hne0 : ℓ ≠ ⟨0, hL⟩ := by
      cases L with
      | zero => omega
      | succ m =>
        simp only [List.finRange_succ, List.tail_cons, List.mem_map] at hℓ
        rcases hℓ with ⟨ℓ', _, rfl⟩
        exact Fin.succ_ne_zero ℓ'
    simp only [physAnsatzLayer, rzLayer, ryLayer]
    have ha : (List.finRange n).map (fun m ↦ placeRZ m (φ' (rzIdx n L ℓ m))) =
        (List.finRange n).map (fun m ↦ placeRZ m (φ (rzIdx n L ℓ m))) :=
      List.map_congr_left fun m _ ↦ by
        have hne : rzIdx n L ℓ m ≠ rzIdx n L ⟨0, hL⟩ k := fun h ↦ hne0 (rzIdx_eq_iff.mp h).1
        simp [φ', Function.update_of_ne hne]
    have hb : (List.finRange n).map (fun m ↦ placeRY m (φ' (ryIdx n L ℓ m))) =
        (List.finRange n).map (fun m ↦ placeRY m (φ (ryIdx n L ℓ m))) :=
      List.map_congr_left fun m _ ↦ by
        simp [φ', Function.update_of_ne (ryIdx_ne_rzIdx n L ℓ m ⟨0, hL⟩ k)]
    rw [ha, hb]
  have hry0 : ryLayer n (fun m ↦ Function.update φ (rzIdx n L ⟨0, hL⟩ k) t (ryIdx n L ⟨0, hL⟩ m)) =
      ryLayer n (fun m ↦ φ (ryIdx n L ⟨0, hL⟩ m)) :=
    List.map_congr_left fun m _ ↦ by
      simp [Function.update_of_ne (ryIdx_ne_rzIdx n L ⟨0, hL⟩ m ⟨0, hL⟩ k)]
  conv_lhs => rw [physAnsatzCircuit, hfinRange]
  rw [List.flatMap_cons, hflat]
  simp only [physAnsatzLayer, hry0, List.append_assoc]

/-- Factoring the first-layer `R_Z` sublayer out of `allToAllAnsatzCircuit n L` when updating a
first-layer `R_Z` angle. -/
theorem allToAllAnsatzCircuit_split_first_rz {n L : ℕ} (hL : 0 < L)
    (φ : Fin (2 * n * L) → ℝ) (k : Fin n) :
    ∃ tail : Circuit n, ∀ t : ℝ,
      allToAllAnsatzCircuit n L (Function.update φ (rzIdx n L ⟨0, hL⟩ k) t) =
        rzLayer n (fun m ↦ Function.update φ (rzIdx n L ⟨0, hL⟩ k) t (rzIdx n L ⟨0, hL⟩ m)) ++
          tail := by
  have hfinRange : List.finRange L = ⟨0, hL⟩ :: (List.finRange L).tail := by
    cases L with
    | zero => omega
    | succ m => simp [List.finRange_succ]
  refine ⟨ryLayer n (fun m ↦ φ (ryIdx n L ⟨0, hL⟩ m)) ++ allToAllEntanglingLayer n ++
      ((List.finRange L).tail).flatMap (allToAllAnsatzLayer n L φ), fun t ↦ ?_⟩
  let φ' := Function.update φ (rzIdx n L ⟨0, hL⟩ k) t
  have hflat : ((List.finRange L).tail).flatMap (allToAllAnsatzLayer n L φ') =
      ((List.finRange L).tail).flatMap (allToAllAnsatzLayer n L φ) := by
    refine List.flatMap_congr fun ℓ hℓ ↦ ?_
    have hne0 : ℓ ≠ ⟨0, hL⟩ := by
      cases L with
      | zero => omega
      | succ m =>
        simp only [List.finRange_succ, List.tail_cons, List.mem_map] at hℓ
        rcases hℓ with ⟨ℓ', _, rfl⟩
        exact Fin.succ_ne_zero ℓ'
    simp only [allToAllAnsatzLayer, rzLayer, ryLayer]
    have ha : (List.finRange n).map (fun m ↦ placeRZ m (φ' (rzIdx n L ℓ m))) =
        (List.finRange n).map (fun m ↦ placeRZ m (φ (rzIdx n L ℓ m))) :=
      List.map_congr_left fun m _ ↦ by
        have hne : rzIdx n L ℓ m ≠ rzIdx n L ⟨0, hL⟩ k := fun h ↦ hne0 (rzIdx_eq_iff.mp h).1
        simp [φ', Function.update_of_ne hne]
    have hb : (List.finRange n).map (fun m ↦ placeRY m (φ' (ryIdx n L ℓ m))) =
        (List.finRange n).map (fun m ↦ placeRY m (φ (ryIdx n L ℓ m))) :=
      List.map_congr_left fun m _ ↦ by
        simp [φ', Function.update_of_ne (ryIdx_ne_rzIdx n L ℓ m ⟨0, hL⟩ k)]
    rw [ha, hb]
  have hry0 : ryLayer n (fun m ↦ Function.update φ (rzIdx n L ⟨0, hL⟩ k) t (ryIdx n L ⟨0, hL⟩ m)) =
      ryLayer n (fun m ↦ φ (ryIdx n L ⟨0, hL⟩ m)) :=
    List.map_congr_left fun m _ ↦ by
      simp [Function.update_of_ne (ryIdx_ne_rzIdx n L ⟨0, hL⟩ m ⟨0, hL⟩ k)]
  conv_lhs => rw [allToAllAnsatzCircuit, hfinRange]
  rw [List.flatMap_cons, hflat]
  simp only [allToAllAnsatzLayer, hry0, List.append_assoc]

/-- Factoring the final-layer `R_Z` sublayer out of `physAnsatzCircuitOrder n L` when updating a
final-layer `R_Z` angle. -/
theorem physAnsatzCircuitOrder_split_last_rz {n L : ℕ} (hL : 0 < L)
    (φ : Fin (2 * n * L) → ℝ) (j : Fin n) :
    let lastL : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
    ∃ pref : Circuit n, ∀ t : ℝ,
      physAnsatzCircuitOrder n L (Function.update φ (rzIdx n L lastL j) t) =
        pref ++
          rzLayer n (fun m ↦ Function.update φ (rzIdx n L lastL j) t (rzIdx n L lastL m)) ++
          nnEntanglingLayer n := by
  intro lastL
  have hfinRange : List.finRange L = (List.finRange L).take (L - 1) ++ [lastL] := by
    have hlt : L - 1 < (List.finRange L).length := by simp; omega
    have hget : (List.finRange L)[L - 1]'hlt = lastL := by simp [lastL]
    conv_lhs => rw [← List.take_append_drop (L - 1) (List.finRange L)]
    rw [List.drop_eq_getElem_cons hlt, hget]
    have hdrop : (List.finRange L).drop (L - 1 + 1) = [] := by
      rw [List.drop_eq_nil_iff]; simp; omega
    rw [hdrop]
  refine ⟨((List.finRange L).take (L - 1)).flatMap (physAnsatzLayerCircuitOrder n L φ) ++
      ryLayer n (fun m ↦ φ (ryIdx n L lastL m)), fun t ↦ ?_⟩
  let φ' := Function.update φ (rzIdx n L lastL j) t
  have htake : ((List.finRange L).take (L - 1)).flatMap (physAnsatzLayerCircuitOrder n L φ') =
      ((List.finRange L).take (L - 1)).flatMap (physAnsatzLayerCircuitOrder n L φ) := by
    refine List.flatMap_congr fun ℓ hℓ ↦ ?_
    have hneL : ℓ ≠ lastL := by
      rcases List.mem_iff_getElem.mp hℓ with ⟨i, hi, heq⟩
      rw [List.length_take] at hi
      have hi1 : i < L - 1 := lt_of_lt_of_le hi (Nat.min_le_left _ _)
      rw [List.getElem_take, List.getElem_finRange] at heq
      intro h; have := congrArg Fin.val h; rw [← heq] at this; dsimp [lastL] at this; omega
    simp only [physAnsatzLayerCircuitOrder, rzLayer, ryLayer]
    have ha : (List.finRange n).map (fun m ↦ placeRY m (φ' (ryIdx n L ℓ m))) =
        (List.finRange n).map (fun m ↦ placeRY m (φ (ryIdx n L ℓ m))) :=
      List.map_congr_left fun m _ ↦ by
        simp [φ', Function.update_of_ne (ryIdx_ne_rzIdx n L ℓ m lastL j)]
    have hb : (List.finRange n).map (fun m ↦ placeRZ m (φ' (rzIdx n L ℓ m))) =
        (List.finRange n).map (fun m ↦ placeRZ m (φ (rzIdx n L ℓ m))) :=
      List.map_congr_left fun m _ ↦ by
        have hne : rzIdx n L ℓ m ≠ rzIdx n L lastL j := fun h ↦ hneL (rzIdx_eq_iff.mp h).1
        simp [φ', Function.update_of_ne hne]
    rw [ha, hb]
  have hryL : ryLayer n (fun m ↦ Function.update φ (rzIdx n L lastL j) t (ryIdx n L lastL m)) =
      ryLayer n (fun m ↦ φ (ryIdx n L lastL m)) :=
    List.map_congr_left fun m _ ↦ by
      simp [Function.update_of_ne (ryIdx_ne_rzIdx n L lastL m lastL j)]
  conv_lhs => rw [physAnsatzCircuitOrder, hfinRange]
  rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, htake]
  simp only [physAnsatzLayerCircuitOrder, hryL, List.append_assoc]

/-- Expectation value `⟨ψ|O|ψ⟩` (real part) of an observable `O` on state `ψ` (Eq. `eq:cost`). -/
noncomputable def expectationVal {n : ℕ} (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (ψ : Qubits n) : ℝ :=
  (∑ y : Fin n → Bool, star (ψ.ofLp y) * (O *ᵥ ψ.ofLp) y).re

/-- Expectation value scales by `‖c‖^2` under scalar multiplication of the state. -/
theorem expectationVal_smul {n : ℕ} (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (c : ℂ) (ψ : Qubits n) :
    expectationVal O (c • ψ) = ‖c‖ ^ 2 * expectationVal O ψ := by
  simp only [expectationVal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul]
  have hsum :
      (∑ y : Fin n → Bool, star (c * ψ.ofLp y) * (c * (O *ᵥ ψ.ofLp) y)) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * ∑ y : Fin n → Bool, star (ψ.ofLp y) * (O *ᵥ ψ.ofLp) y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [star_mul, mul_comm (star (ψ.ofLp y)) (star c)]
    calc
      star c * star (ψ.ofLp y) * (c * (O *ᵥ ψ.ofLp) y)
          = (star c * c) * (star (ψ.ofLp y) * (O *ᵥ ψ.ofLp) y) := by ring
      _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (star (ψ.ofLp y) * (O *ᵥ ψ.ofLp) y) := by rw [hc]
  rw [hsum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Parallelogram law for the quadratic form `ψ ↦ expectationVal O ψ`. -/
theorem expectationVal_parallelogram {n : ℕ} (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (u v : Qubits n) :
    expectationVal O (u + v) + expectationVal O (u - v) =
      2 * expectationVal O u + 2 * expectationVal O v := by
  simp only [expectationVal, WithLp.ofLp_add, WithLp.ofLp_sub, Matrix.mulVec_add,
    Matrix.mulVec_sub, ← Complex.add_re, ← Finset.sum_add_distrib]
  have h2 : 2 * (∑ y : Fin n → Bool, star (u.ofLp y) * (O *ᵥ u.ofLp) y).re +
      2 * (∑ y : Fin n → Bool, star (v.ofLp y) * (O *ᵥ v.ofLp) y).re =
      (∑ y : Fin n → Bool,
        (2 * (star (u.ofLp y) * (O *ᵥ u.ofLp) y) +
          2 * (star (v.ofLp y) * (O *ᵥ v.ofLp) y))).re := by
    simp only [Complex.re_sum, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h2]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Pi.add_apply, Pi.sub_apply, star_add, star_sub]
  ring

/-- Single-qubit Pauli-`Z` observable `σ_Z^{(k)}` acting on qubit `k` of an `n`-qubit register. -/
noncomputable def pauliZMatrix (n : ℕ) (k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if x k then (-1 : ℂ) else 1

/-- `pauliZMatrix n k` is Hermitian. -/
theorem isHermitian_pauliZMatrix (n : ℕ) (k : Fin n) : (pauliZMatrix n k).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, pauliZMatrix, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; cases x k <;> simp
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

/-- `pauliZMatrix n k` coincides with placing `Cslib.Quantum.Gate.pauliZ` on qubit `k`. -/
theorem pauliZMatrix_eq_place_pauliZ (n : ℕ) (k : Fin n) :
    pauliZMatrix n k = (place (wireOne k) Gate.pauliZ : Matrix _ _ ℂ) := by
  ext y x
  rw [pauliZMatrix, Matrix.diagonal_apply, place_apply]
  by_cases h : y = x
  · subst h
    simp [Gate.pauliZ_apply]
  · simp only [h, ↓reduceIte]
    split_ifs with hoff
    · rw [Gate.pauliZ_apply]
      have hne : y k ≠ x k := by
        intro heq
        apply h
        funext j
        by_cases hj : j = k
        · subst hj; exact heq
        · exact hoff j (by rintro ⟨i, hi⟩; exact hj hi.symm)
      simp [hne]
    · rfl

/-- Single-qubit Pauli-`Z` expectation value `f_k(ψ) = ⟨ψ|σ_Z^{(k)}|ψ⟩` (Eq. `eq:output`). -/
noncomputable def pauliZExpect {n : ℕ} (k : Fin n) (ψ : Qubits n) : ℝ :=
  expectationVal (pauliZMatrix n k) ψ

/-- Pauli-`Z` expectation scales by `‖c‖^2` under scalar multiplication of the state. -/
theorem pauliZExpect_smul {n : ℕ} (k : Fin n) (c : ℂ) (ψ : Qubits n) :
    pauliZExpect k (c • ψ) = ‖c‖ ^ 2 * pauliZExpect k ψ :=
  expectationVal_smul (pauliZMatrix n k) c ψ

/-- Vector of all `n` single-qubit Pauli-`Z` expectations `f(ψ) = (f_0(ψ), …, f_{n-1}(ψ))`. -/
noncomputable def pauliZVector {n : ℕ} (ψ : Qubits n) : Fin n → ℝ :=
  fun k ↦ pauliZExpect k ψ

@[simp]
theorem pauliZVector_apply {n : ℕ} (ψ : Qubits n) (k : Fin n) :
    pauliZVector ψ k = pauliZExpect k ψ := by
  rfl

/-- Explicit computational-basis formula `f_k(ψ) = ∑_x (-1)^{x_k} ‖ψ_x‖^2`. -/
theorem pauliZExpect_eq_sum {n : ℕ} (k : Fin n) (ψ : Qubits n) :
    pauliZExpect k ψ =
      ∑ x : Fin n → Bool, (if x k then (-1 : ℝ) else 1) * ‖ψ.ofLp x‖ ^ 2 := by
  simp only [pauliZExpect, expectationVal, pauliZMatrix, Matrix.mulVec_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hnorm : (star (ψ.ofLp x) * ψ.ofLp x).re = ‖ψ.ofLp x‖ ^ 2 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  cases hx : x k
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, hnorm]
  · simp only [↓reduceIte, neg_mul, one_mul, mul_neg, Complex.neg_re, hnorm]

/-- Every single-qubit Pauli-`Z` expectation value of a unit state lies in `[-1, 1]`. -/
theorem abs_pauliZExpect_le_one {n : ℕ} (k : Fin n) {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    |pauliZExpect k ψ| ≤ 1 := by
  rw [pauliZExpect_eq_sum]
  have hsum_norm : (∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2) = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq ψ
    rw [hψ, one_pow] at hsq
    simpa [Real.norm_eq_abs] using hsq.symm
  calc
    |∑ x : Fin n → Bool, (if x k then (-1 : ℝ) else 1) * ‖ψ.ofLp x‖ ^ 2|
        ≤ ∑ x : Fin n → Bool, |(if x k then (-1 : ℝ) else 1) * ‖ψ.ofLp x‖ ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖ψ.ofLp x‖)]
          cases x k <;> simp
    _ = 1 := hsum_norm

/-! ### Parameter-shift rule (`eq:param_shift`, `main.tex:108`) -/

private lemma trig_paramShift_hasDerivAt (a b c θ : ℝ) :
    HasDerivAt (fun t ↦ a + b * Real.cos t + c * Real.sin t)
      (((a + b * Real.cos (θ + Real.pi / 2) + c * Real.sin (θ + Real.pi / 2)) -
        (a + b * Real.cos (θ - Real.pi / 2) + c * Real.sin (θ - Real.pi / 2))) / 2) θ := by
  have hd : HasDerivAt (fun t ↦ a + b * Real.cos t + c * Real.sin t)
      (0 + b * (-Real.sin θ) + c * Real.cos θ) θ := by
    exact ((hasDerivAt_const θ a).add ((Real.hasDerivAt_cos θ).const_mul b)).add
      ((Real.hasDerivAt_sin θ).const_mul c)
  convert hd using 1
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  ring

/-- Decomposition of a placed `R_Y(θ)` gate into `cos(θ/2) • I + sin(θ/2) • K_Y`. -/
private noncomputable def placeRYGen {n : ℕ} (k : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦
    if ∀ j, j ≠ k → y j = x j then
      if y k = false then (if x k = false then 0 else -1)
      else (if x k = false then 1 else 0)
    else 0

private lemma placeRY_matrix_decomp {n : ℕ} (k : Fin n) (θ : ℝ) :
    ((placeRY k θ).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix _ _ ℂ) +
        (Real.sin (θ / 2) : ℂ) • placeRYGen k := by
  ext y x
  rw [PlacedGate.matrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply, placeRYGen, Matrix.of_apply, smul_eq_mul, smul_eq_mul]
  have hcond :
      (∀ j, (¬∃ i : Fin 1, wireOne k i = j) → y j = x j) ↔ ∀ j, j ≠ k → y j = x j := by
    constructor
    · intro h j hj; exact h j (by rintro ⟨i, hi⟩; exact hj hi.symm)
    · intro h j hj; exact h j (fun heq ↦ hj ⟨0, heq.symm⟩)
  change (if ∀ j, (¬∃ i : Fin 1, wireOne k i = j) → y j = x j then
      (gateRY θ : Matrix _ _ ℂ) (y ∘ wireOne k) (x ∘ wireOne k) else 0) = _
  rw [if_congr hcond rfl rfl]
  simp only [gateRY_apply, Function.comp_apply, wireOne_apply]
  by_cases hoff : ∀ j, j ≠ k → y j = x j
  · have heq : y = x ↔ y k = x k := by
      constructor
      · intro h; rw [h]
      · intro h; funext j; by_cases hj : j = k
        · subst hj; exact h
        · exact hoff j hj
    rw [ite_eq_left_of_eq_true _ _ (eq_true hoff), ite_eq_left_of_eq_true _ _ (eq_true hoff),
      if_congr heq rfl rfl]
    cases hy : y k <;> cases hx : x k <;> simp
  · have hne : y ≠ x := fun h ↦ hoff (fun j _ ↦ congrFun h j)
    simp only [hoff, hne, ↓reduceIte, mul_zero, add_zero]

/-- Decomposition of a placed `R_Z(θ)` gate into `cos(θ/2) • I + sin(θ/2) • K_Z`. -/
private noncomputable def placeRZGen {n : ℕ} (k : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x ↦ (if x k then Complex.I else -Complex.I)

private lemma placeRZ_matrix_decomp {n : ℕ} (k : Fin n) (θ : ℝ) :
    ((placeRZ k θ).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix _ _ ℂ) +
        (Real.sin (θ / 2) : ℂ) • placeRZGen k := by
  ext y x
  rw [PlacedGate.matrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply, placeRZGen, Matrix.diagonal_apply, smul_eq_mul, smul_eq_mul]
  have hcond :
      (∀ j, (¬∃ i : Fin 1, wireOne k i = j) → y j = x j) ↔ ∀ j, j ≠ k → y j = x j := by
    constructor
    · intro h j hj; exact h j (by rintro ⟨i, hi⟩; exact hj hi.symm)
    · intro h j hj; exact h j (fun heq ↦ hj ⟨0, heq.symm⟩)
  change (if ∀ j, (¬∃ i : Fin 1, wireOne k i = j) → y j = x j then
      (gateRZ θ : Matrix _ _ ℂ) (y ∘ wireOne k) (x ∘ wireOne k) else 0) = _
  rw [if_congr hcond rfl rfl]
  simp only [gateRZ_apply_trig, Function.comp_apply, wireOne_apply]
  by_cases h : y = x
  · subst h
    simp only [↓reduceIte, mul_one]
    cases y k <;> simp <;> ring
  · simp only [h, ↓reduceIte, mul_zero, add_zero]
    by_cases hoff : ∀ j, j ≠ k → y j = x j
    · have hne : y k ≠ x k := fun hk ↦ h (funext fun j ↦ by
        by_cases hj : j = k
        · subst hj; exact hk
        · exact hoff j hj)
      simp only [hne, ↓reduceIte, ite_self]
    · simp only [hoff, ↓reduceIte]

private lemma expectationVal_linear_trig {n : ℕ}
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (v w : (Fin n → Bool) → ℂ) :
    ∃ a b c : ℝ, ∀ θ : ℝ,
      (∑ y : Fin n → Bool,
          star ((Real.cos (θ / 2) : ℂ) * v y + (Real.sin (θ / 2) : ℂ) * w y) *
            ((Real.cos (θ / 2) : ℂ) * (O *ᵥ v) y + (Real.sin (θ / 2) : ℂ) * (O *ᵥ w) y)).re =
        a + b * Real.cos θ + c * Real.sin θ := by
  let S₀₀ : ℝ := (∑ y, star (v y) * (O *ᵥ v) y).re
  let S₁₁ : ℝ := (∑ y, star (w y) * (O *ᵥ w) y).re
  let S₀₁ : ℝ := (∑ y, (star (v y) * (O *ᵥ w) y + star (w y) * (O *ᵥ v) y)).re
  refine ⟨(S₀₀ + S₁₁) / 2, (S₀₀ - S₁₁) / 2, S₀₁ / 2, fun θ ↦ ?_⟩
  have hexpand :
      (∑ y : Fin n → Bool,
          star ((Real.cos (θ / 2) : ℂ) * v y + (Real.sin (θ / 2) : ℂ) * w y) *
            ((Real.cos (θ / 2) : ℂ) * (O *ᵥ v) y + (Real.sin (θ / 2) : ℂ) * (O *ᵥ w) y)) =
        ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) * (∑ y, star (v y) * (O *ᵥ v) y) +
        ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) * (∑ y, star (w y) * (O *ᵥ w) y) +
        ((Real.cos (θ / 2) * Real.sin (θ / 2) : ℝ) : ℂ) *
          (∑ y, (star (v y) * (O *ᵥ w) y + star (w y) * (O *ᵥ v) y)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow,
      Complex.ofReal_mul]
    ring
  rw [hexpand]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rwa [h2] at this
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rwa [h2] at this
  have hpyth : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  change Real.cos (θ / 2) ^ 2 * S₀₀ + Real.sin (θ / 2) ^ 2 * S₁₁ +
      Real.cos (θ / 2) * Real.sin (θ / 2) * S₀₁ =
    (S₀₀ + S₁₁) / 2 + (S₀₀ - S₁₁) / 2 * Real.cos θ + S₀₁ / 2 * Real.sin θ
  rw [hcos, hsin]
  linear_combination (-(S₀₀ + S₁₁) / 2) * hpyth.symm

private lemma expectationVal_decomp_trig {n : ℕ}
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (C₁ C₂ : Circuit n)
    (g : ℝ → PlacedGate n)
    (K : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hdecomp : ∀ θ : ℝ, ((g θ).matrix : Matrix _ _ ℂ) =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix _ _ ℂ) + (Real.sin (θ / 2) : ℂ) • K) :
    ∃ a b c : ℝ, ∀ θ : ℝ,
      expectationVal O (pqcState (C₁ ++ [g θ] ++ C₂)) =
        a + b * Real.cos θ + c * Real.sin θ := by
  let ψ₀ : (Fin n → Bool) → ℂ := (C₁.run (fun _ ↦ false)).ofLp
  let U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := C₂.matrix
  let v : (Fin n → Bool) → ℂ := U₂ *ᵥ ψ₀
  let w : (Fin n → Bool) → ℂ := U₂ *ᵥ (K *ᵥ ψ₀)
  obtain ⟨a, b, c, h⟩ := expectationVal_linear_trig O v w
  refine ⟨a, b, c, fun θ ↦ ?_⟩
  have hstate : (pqcState (C₁ ++ [g θ] ++ C₂)).ofLp =
      (Real.cos (θ / 2) : ℂ) • v + (Real.sin (θ / 2) : ℂ) • w := by
    rw [pqcState, Circuit.run, Circuit.eval_append, Circuit.eval_append, Circuit.eval_cons,
      Circuit.eval_nil]
    simp only [Circuit.eval, PlacedGate.eval, unitaryEquiv_apply]
    change U₂ *ᵥ (((g θ).matrix : Matrix _ _ ℂ) *ᵥ ψ₀) = _
    rw [hdecomp θ, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rw [expectationVal, hstate, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h θ

/-- **Parameter-shift rule for `R_Y` gates** (Eq. `eq:param_shift`, `main.tex:108`):
the derivative with respect to any `R_Y` angle equals half the difference of the expectation
values evaluated at `θ + π/2` and `θ - π/2`. -/
theorem hasDerivAt_expectationVal_paramShift_ry {n : ℕ}
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (C₁ C₂ : Circuit n) (k : Fin n) (θ : ℝ) :
    HasDerivAt (fun t ↦ expectationVal O (pqcState (C₁ ++ [placeRY k t] ++ C₂)))
      ((expectationVal O (pqcState (C₁ ++ [placeRY k (θ + Real.pi / 2)] ++ C₂)) -
        expectationVal O (pqcState (C₁ ++ [placeRY k (θ - Real.pi / 2)] ++ C₂))) / 2) θ := by
  obtain ⟨a, b, c, h⟩ :=
    expectationVal_decomp_trig O C₁ C₂ (placeRY k) (placeRYGen k) (placeRY_matrix_decomp k)
  simpa only [← h] using trig_paramShift_hasDerivAt a b c θ

/-- **Parameter-shift rule for `R_Z` gates** (Eq. `eq:param_shift`, `main.tex:108`):
the derivative with respect to any `R_Z` angle equals half the difference of the expectation
values evaluated at `θ + π/2` and `θ - π/2`. -/
theorem hasDerivAt_expectationVal_paramShift_rz {n : ℕ}
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (C₁ C₂ : Circuit n) (k : Fin n) (θ : ℝ) :
    HasDerivAt (fun t ↦ expectationVal O (pqcState (C₁ ++ [placeRZ k t] ++ C₂)))
      ((expectationVal O (pqcState (C₁ ++ [placeRZ k (θ + Real.pi / 2)] ++ C₂)) -
        expectationVal O (pqcState (C₁ ++ [placeRZ k (θ - Real.pi / 2)] ++ C₂))) / 2) θ := by
  obtain ⟨a, b, c, h⟩ :=
    expectationVal_decomp_trig O C₁ C₂ (placeRZ k) (placeRZGen k) (placeRZ_matrix_decomp k)
  simpa only [← h] using trig_paramShift_hasDerivAt a b c θ

private lemma list_map_split_fin {m : ℕ} {α : Type*} (f : Fin m → α) (k : Fin m) :
    (List.finRange m).map f =
      ((List.finRange m).take k.1).map f ++ [f k] ++
        ((List.finRange m).drop (k.1 + 1)).map f := by
  have hlt : k.1 < (List.finRange m).length := by simp
  have hget : (List.finRange m)[k.1]'hlt = k := by simp
  conv_lhs => rw [← List.take_append_drop k.1 (List.finRange m)]
  rw [List.drop_eq_getElem_cons hlt, hget]
  simp [List.map_append]

private lemma mem_take_finRange_lt {m : ℕ} {k x : Fin m}
    (hx : x ∈ (List.finRange m).take k.1) : x.1 < k.1 := by
  rcases List.mem_iff_getElem.mp hx with ⟨i, hi, heq⟩
  rw [List.length_take] at hi
  have hi1 : i < k.1 := lt_of_lt_of_le hi (Nat.min_le_left _ _)
  rw [List.getElem_take, List.getElem_finRange] at heq
  rw [← heq]; exact hi1

private lemma mem_drop_finRange_gt {m : ℕ} {k x : Fin m}
    (hx : x ∈ (List.finRange m).drop (k.1 + 1)) : k.1 < x.1 := by
  rcases List.mem_iff_getElem.mp hx with ⟨i, hi, heq⟩
  rw [List.getElem_drop, List.getElem_finRange] at heq
  rw [← heq]; dsimp; omega

private lemma physAnsatzCircuit_split_ry {n L : ℕ} (φ : Fin (2 * n * L) → ℝ)
    (ℓ : Fin L) (k : Fin n) :
    ∃ C₁ C₂ : Circuit n, ∀ t : ℝ,
      physAnsatzCircuit n L (Function.update φ (ryIdx n L ℓ k) t) =
        C₁ ++ [placeRY k t] ++ C₂ := by
  let beforeLayers : Circuit n :=
    ((List.finRange L).take ℓ.1).flatMap (physAnsatzLayer n L φ)
  let afterLayers : Circuit n :=
    ((List.finRange L).drop (ℓ.1 + 1)).flatMap (physAnsatzLayer n L φ)
  let beforeRY : Circuit n :=
    rzLayer n (fun m ↦ φ (rzIdx n L ℓ m)) ++
      ((List.finRange n).take k.1).map (fun m ↦ placeRY m (φ (ryIdx n L ℓ m)))
  let afterRY : Circuit n :=
    ((List.finRange n).drop (k.1 + 1)).map (fun m ↦ placeRY m (φ (ryIdx n L ℓ m))) ++
      nnEntanglingLayer n
  refine ⟨beforeLayers ++ beforeRY, afterRY ++ afterLayers, fun t ↦ ?_⟩
  let φ' := Function.update φ (ryIdx n L ℓ k) t
  have hlayer_ne : ∀ ℓ' : Fin L, ℓ' ≠ ℓ →
      physAnsatzLayer n L φ' ℓ' = physAnsatzLayer n L φ ℓ' := by
    intro ℓ' hne
    simp only [physAnsatzLayer, rzLayer, ryLayer]
    have h1 : (List.finRange n).map (fun m ↦ placeRZ m (φ' (rzIdx n L ℓ' m))) =
        (List.finRange n).map (fun m ↦ placeRZ m (φ (rzIdx n L ℓ' m))) :=
      List.map_congr_left fun m _ ↦ by
        simp [φ', Function.update_of_ne (ryIdx_ne_rzIdx n L ℓ k ℓ' m).symm]
    have h2 : (List.finRange n).map (fun m ↦ placeRY m (φ' (ryIdx n L ℓ' m))) =
        (List.finRange n).map (fun m ↦ placeRY m (φ (ryIdx n L ℓ' m))) :=
      List.map_congr_left fun m _ ↦ by
        have hne' : ryIdx n L ℓ' m ≠ ryIdx n L ℓ k := fun h ↦ hne (ryIdx_eq_iff.mp h).1
        simp [φ', Function.update_of_ne hne']
    rw [h1, h2]
  have htake : ((List.finRange L).take ℓ.1).flatMap (physAnsatzLayer n L φ') = beforeLayers :=
    List.flatMap_congr fun ℓ' hℓ' ↦
      hlayer_ne ℓ' (fun h ↦ Nat.ne_of_lt (mem_take_finRange_lt hℓ') (congrArg Fin.val h))
  have hdrop :
      ((List.finRange L).drop (ℓ.1 + 1)).flatMap (physAnsatzLayer n L φ') = afterLayers :=
    List.flatMap_congr fun ℓ' hℓ' ↦
      hlayer_ne ℓ' (fun h ↦ Nat.ne_of_gt (mem_drop_finRange_gt hℓ') (congrArg Fin.val h))
  have hcur : physAnsatzLayer n L φ' ℓ = beforeRY ++ [placeRY k t] ++ afterRY := by
    simp only [physAnsatzLayer, beforeRY, afterRY]
    have hrz : rzLayer n (fun m ↦ φ' (rzIdx n L ℓ m)) = rzLayer n (fun m ↦ φ (rzIdx n L ℓ m)) :=
      List.map_congr_left fun m _ ↦ by
        simp [φ', Function.update_of_ne (ryIdx_ne_rzIdx n L ℓ k ℓ m).symm]
    have hry : ryLayer n (fun m ↦ φ' (ryIdx n L ℓ m)) =
        ((List.finRange n).take k.1).map (fun m ↦ placeRY m (φ (ryIdx n L ℓ m))) ++
        [placeRY k t] ++
        ((List.finRange n).drop (k.1 + 1)).map (fun m ↦ placeRY m (φ (ryIdx n L ℓ m))) := by
      rw [ryLayer, list_map_split_fin _ k]
      have h1 : ((List.finRange n).take k.1).map (fun m ↦ placeRY m (φ' (ryIdx n L ℓ m))) =
          ((List.finRange n).take k.1).map (fun m ↦ placeRY m (φ (ryIdx n L ℓ m))) :=
        List.map_congr_left fun m hm ↦ by
          have hne' : ryIdx n L ℓ m ≠ ryIdx n L ℓ k := fun h ↦
            Nat.ne_of_lt (mem_take_finRange_lt hm) (congrArg Fin.val (ryIdx_eq_iff.mp h).2)
          simp [φ', Function.update_of_ne hne']
      have h2 : ((List.finRange n).drop (k.1 + 1)).map (fun m ↦ placeRY m (φ' (ryIdx n L ℓ m))) =
          ((List.finRange n).drop (k.1 + 1)).map (fun m ↦ placeRY m (φ (ryIdx n L ℓ m))) :=
        List.map_congr_left fun m hm ↦ by
          have hne' : ryIdx n L ℓ m ≠ ryIdx n L ℓ k := fun h ↦
            Nat.ne_of_gt (mem_drop_finRange_gt hm) (congrArg Fin.val (ryIdx_eq_iff.mp h).2)
          simp [φ', Function.update_of_ne hne']
      have h3 : placeRY k (φ' (ryIdx n L ℓ k)) = placeRY k t := by simp [φ']
      rw [h1, h2, h3]
    rw [hrz, hry]
    simp [List.append_assoc]
  have hsplit : (List.finRange L) =
      (List.finRange L).take ℓ.1 ++ [ℓ] ++ (List.finRange L).drop (ℓ.1 + 1) := by
    simpa using list_map_split_fin id ℓ
  rw [physAnsatzCircuit]
  conv_lhs => rw [hsplit]
  rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, htake, hdrop, hcur]
  simp [List.append_assoc]

private lemma physAnsatzCircuit_split_rz {n L : ℕ} (φ : Fin (2 * n * L) → ℝ)
    (ℓ : Fin L) (k : Fin n) :
    ∃ C₁ C₂ : Circuit n, ∀ t : ℝ,
      physAnsatzCircuit n L (Function.update φ (rzIdx n L ℓ k) t) =
        C₁ ++ [placeRZ k t] ++ C₂ := by
  let beforeLayers : Circuit n :=
    ((List.finRange L).take ℓ.1).flatMap (physAnsatzLayer n L φ)
  let afterLayers : Circuit n :=
    ((List.finRange L).drop (ℓ.1 + 1)).flatMap (physAnsatzLayer n L φ)
  let beforeRZ : Circuit n :=
    ((List.finRange n).take k.1).map (fun m ↦ placeRZ m (φ (rzIdx n L ℓ m)))
  let afterRZ : Circuit n :=
    ((List.finRange n).drop (k.1 + 1)).map (fun m ↦ placeRZ m (φ (rzIdx n L ℓ m))) ++
      ryLayer n (fun m ↦ φ (ryIdx n L ℓ m)) ++ nnEntanglingLayer n
  refine ⟨beforeLayers ++ beforeRZ, afterRZ ++ afterLayers, fun t ↦ ?_⟩
  let φ' := Function.update φ (rzIdx n L ℓ k) t
  have hlayer_ne : ∀ ℓ' : Fin L, ℓ' ≠ ℓ →
      physAnsatzLayer n L φ' ℓ' = physAnsatzLayer n L φ ℓ' := by
    intro ℓ' hne
    simp only [physAnsatzLayer, rzLayer, ryLayer]
    have h1 : (List.finRange n).map (fun m ↦ placeRZ m (φ' (rzIdx n L ℓ' m))) =
        (List.finRange n).map (fun m ↦ placeRZ m (φ (rzIdx n L ℓ' m))) :=
      List.map_congr_left fun m _ ↦ by
        have hne' : rzIdx n L ℓ' m ≠ rzIdx n L ℓ k := fun h ↦ hne (rzIdx_eq_iff.mp h).1
        simp [φ', Function.update_of_ne hne']
    have h2 : (List.finRange n).map (fun m ↦ placeRY m (φ' (ryIdx n L ℓ' m))) =
        (List.finRange n).map (fun m ↦ placeRY m (φ (ryIdx n L ℓ' m))) :=
      List.map_congr_left fun m _ ↦ by
        simp [φ', Function.update_of_ne (ryIdx_ne_rzIdx n L ℓ' m ℓ k)]
    rw [h1, h2]
  have htake : ((List.finRange L).take ℓ.1).flatMap (physAnsatzLayer n L φ') = beforeLayers :=
    List.flatMap_congr fun ℓ' hℓ' ↦
      hlayer_ne ℓ' (fun h ↦ Nat.ne_of_lt (mem_take_finRange_lt hℓ') (congrArg Fin.val h))
  have hdrop :
      ((List.finRange L).drop (ℓ.1 + 1)).flatMap (physAnsatzLayer n L φ') = afterLayers :=
    List.flatMap_congr fun ℓ' hℓ' ↦
      hlayer_ne ℓ' (fun h ↦ Nat.ne_of_gt (mem_drop_finRange_gt hℓ') (congrArg Fin.val h))
  have hcur : physAnsatzLayer n L φ' ℓ = beforeRZ ++ [placeRZ k t] ++ afterRZ := by
    simp only [physAnsatzLayer, beforeRZ, afterRZ]
    have hry : ryLayer n (fun m ↦ φ' (ryIdx n L ℓ m)) = ryLayer n (fun m ↦ φ (ryIdx n L ℓ m)) :=
      List.map_congr_left fun m _ ↦ by
        simp [φ', Function.update_of_ne (ryIdx_ne_rzIdx n L ℓ m ℓ k)]
    have hrz : rzLayer n (fun m ↦ φ' (rzIdx n L ℓ m)) =
        ((List.finRange n).take k.1).map (fun m ↦ placeRZ m (φ (rzIdx n L ℓ m))) ++
        [placeRZ k t] ++
        ((List.finRange n).drop (k.1 + 1)).map (fun m ↦ placeRZ m (φ (rzIdx n L ℓ m))) := by
      rw [rzLayer, list_map_split_fin _ k]
      have h1 : ((List.finRange n).take k.1).map (fun m ↦ placeRZ m (φ' (rzIdx n L ℓ m))) =
          ((List.finRange n).take k.1).map (fun m ↦ placeRZ m (φ (rzIdx n L ℓ m))) :=
        List.map_congr_left fun m hm ↦ by
          have hne' : rzIdx n L ℓ m ≠ rzIdx n L ℓ k := fun h ↦
            Nat.ne_of_lt (mem_take_finRange_lt hm) (congrArg Fin.val (rzIdx_eq_iff.mp h).2)
          simp [φ', Function.update_of_ne hne']
      have h2 : ((List.finRange n).drop (k.1 + 1)).map (fun m ↦ placeRZ m (φ' (rzIdx n L ℓ m))) =
          ((List.finRange n).drop (k.1 + 1)).map (fun m ↦ placeRZ m (φ (rzIdx n L ℓ m))) :=
        List.map_congr_left fun m hm ↦ by
          have hne' : rzIdx n L ℓ m ≠ rzIdx n L ℓ k := fun h ↦
            Nat.ne_of_gt (mem_drop_finRange_gt hm) (congrArg Fin.val (rzIdx_eq_iff.mp h).2)
          simp [φ', Function.update_of_ne hne']
      have h3 : placeRZ k (φ' (rzIdx n L ℓ k)) = placeRZ k t := by simp [φ']
      rw [h1, h2, h3]
    rw [hry, hrz]
    simp [List.append_assoc]
  have hsplit : (List.finRange L) =
      (List.finRange L).take ℓ.1 ++ [ℓ] ++ (List.finRange L).drop (ℓ.1 + 1) := by
    simpa using list_map_split_fin id ℓ
  rw [physAnsatzCircuit]
  conv_lhs => rw [hsplit]
  rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, htake, hdrop, hcur]
  simp [List.append_assoc]

/-- **Parameter-shift rule for the physics-structured ansatz** (Eq. `eq:param_shift`,
`main.tex:108`): for every parameter `j : Fin (2 * n * L)` and every observable `O`,
the coordinate partial derivative of `φ ↦ expectationVal O (pqcState (physAnsatzCircuit n L φ))`
equals half the difference at `φ + (π/2) e_j` and `φ - (π/2) e_j`. -/
theorem hasDerivAt_expectationVal_physAnsatz_paramShift {n L : ℕ}
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (φ : Fin (2 * n * L) → ℝ) (j : Fin (2 * n * L)) :
    HasDerivAt
      (fun t ↦ expectationVal O (pqcState (physAnsatzCircuit n L (Function.update φ j t))))
      ((expectationVal O
          (pqcState (physAnsatzCircuit n L (Function.update φ j (φ j + Real.pi / 2)))) -
        expectationVal O
          (pqcState (physAnsatzCircuit n L (Function.update φ j (φ j - Real.pi / 2))))) / 2)
      (φ j) := by
  rcases exists_ryIdx_or_rzIdx j with ⟨ℓ, k, rfl⟩ | ⟨ℓ, k, rfl⟩
  · obtain ⟨C₁, C₂, hsplit⟩ := physAnsatzCircuit_split_ry φ ℓ k
    simpa only [← hsplit] using
      hasDerivAt_expectationVal_paramShift_ry O C₁ C₂ k (φ (ryIdx n L ℓ k))
  · obtain ⟨C₁, C₂, hsplit⟩ := physAnsatzCircuit_split_rz φ ℓ k
    simpa only [← hsplit] using
      hasDerivAt_expectationVal_paramShift_rz O C₁ C₂ k (φ (rzIdx n L ℓ k))

end Papers.arxiv_2604_09957
