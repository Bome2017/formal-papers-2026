module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Schwiering, Timo Ziegler, Lennart
   Binkowski, Benjamin Sambale, "Exhaustive and feasible parametrisation with applications to
   the travelling salesperson problem", arXiv:2604.24297, https://arxiv.org/abs/2604.24297.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24297.Pipeline
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Ancilla Circuit Implementation of Exponentiated Involutions and Architecture Connectivity

This module formalizes the gate-level ancilla circuit construction from Section 4
(`main.tex:575-581`, `figure:ImplementationOfExponentiatedInvolution`, `main.tex:611-621`) and
the star-augmented nearest-neighbour qubit architecture from Section 5.1
(`figure:Connectivity`, `main.tex:647-691`) of Schwiering, Ziegler, Binkowski, and Sambale
(`arXiv:2604.24297`), built directly on `Cslib.Quantum.Circuit` and `Cslib.Quantum.PlacedGate`.

## Main definitions

* `Papers.arxiv_2604_24297.gateRX`: rotational Pauli-X gate `RX(φ) = e^{-i (φ / 2) X}`.
* `Papers.arxiv_2604_24297.gateSwap`: 2-qubit `SWAP` gate.
* `Papers.arxiv_2604_24297.gateFredkin`: 3-qubit controlled-`SWAP` (Fredkin) gate.
* `Papers.arxiv_2604_24297.placedNot`, `Papers.arxiv_2604_24297.placedSwap`,
  `Papers.arxiv_2604_24297.placedFredkin`: placed gates on an `m`-qubit register.
* `Papers.arxiv_2604_24297.ancillaEmbed`: isometric embedding `|ψ⟩ ↦ |ψ⟩ ⊗ |a⟩` of `m` data
  qubits with ancilla qubit `Fin.last m` in basis state `a`.
* `Papers.arxiv_2604_24297.controlledAncilla`: the controlled unitary `C(U)` on `m + 1` qubits
  controlled on ancilla `Fin.last m`.
* `Papers.arxiv_2604_24297.ancillaExpCircuit`: the 1-ancilla gate circuit implementing
  `e^{-i θ U}` (`figure:ImplementationOfExponentiatedInvolution`).
* `Papers.arxiv_2604_24297.starAugmentedChain` and `Papers.arxiv_2604_24297.RespectsArch`:
  the star-augmented nearest-neighbour connectivity graph (`figure:Connectivity`) and gate
  architecture compliance.

## Main results

* `Papers.arxiv_2604_24297.ancilla_exp_involution_identity` and
  `Papers.arxiv_2604_24297.ancillaExpCircuit_eval`: exact ancilla-circuit identity
  `((H ⊗ 1) C(U) (RX(2θ) ⊗ 1) C(U) (H ⊗ 1)) (|ψ⟩ ⊗ |0⟩) = (e^{-i θ U} |ψ⟩) ⊗ |0⟩`
  (`main.tex:579`, `figure:ImplementationOfExponentiatedInvolution`).
* `Papers.arxiv_2604_24297.controlledAncilla_mul`: `C(U · V) = C(U) · C(V)`.
* `Papers.arxiv_2604_24297.placedFredkin_matrix_eq_controlledAncilla`: each Fredkin gate
  equals `C(SWAP)`.
* `Papers.arxiv_2604_24297.pauliXPrepCircuit_eval`: explicit 1-qubit `X`-gate layer preparing
  `|x⟩` from `|0⟩` (`main.tex:571`).
-/

public section

namespace Papers.arxiv_2604_24297

open Cslib.Quantum Matrix

/-! ### Elementary gates: `X`, `RX`, `SWAP`, and Fredkin (`CSWAP`) -/

/-- `Gate.not` (Pauli-X) is an involution: `X² = 1`. -/
theorem gate_not_mul_self : Gate.not * Gate.not = 1 := by
  change Gate.ofPerm _ * Gate.ofPerm _ = 1
  rw [← gate_ofPerm_mul]
  convert gate_ofPerm_one
  ext x i
  fin_cases i
  simp [Function.Involutive.toPerm]

/-- The rotational Pauli-X gate `RX(φ) = e^{-i (φ / 2) X}` (`main.tex:579`). -/
noncomputable def gateRX (φ : ℝ) : Gate 1 :=
  expInvolution Gate.not gate_not_mul_self (φ / 2)

/-- Entry formula for `gateRX (2 * θ) = cos(θ) · 1 - i sin(θ) · X`. -/
theorem gateRX_two_mul_coe (θ : ℝ) :
    (gateRX (2 * θ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (Real.cos θ : ℂ) • (1 : Matrix _ _ ℂ) -
        (Complex.I * (Real.sin θ : ℂ)) • (Gate.not : Matrix _ _ ℂ) := by
  have hhalf : 2 * θ / 2 = θ := by ring
  simpa [gateRX, hhalf] using expInvolution_coe Gate.not gate_not_mul_self θ

/-- The 2-qubit `SWAP` gate `|a, b⟩ ↦ |b, a⟩` (`main.tex:644`). -/
noncomputable def gateSwap : Gate 2 :=
  Gate.ofInvolutive (fun x => fun i => x (Equiv.swap (0 : Fin 2) 1 i)) fun x => by
    funext i
    simp

/-- `gateSwap` is an involution (`SWAP² = 1`). -/
theorem gateSwap_mul_self : gateSwap * gateSwap = 1 := by
  change Gate.ofPerm _ * Gate.ofPerm _ = 1
  rw [← gate_ofPerm_mul]
  convert gate_ofPerm_one
  ext x i
  simp [Function.Involutive.toPerm]

private def fredkinPerm : Equiv.Perm (Fin 3 → Bool) :=
  Function.Involutive.toPerm
    (fun x i => if x 0 then x (Equiv.swap (1 : Fin 3) 2 i) else x i) fun x => by
      funext i
      dsimp only
      have hsw0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
      by_cases hx : x 0 = true <;> simp [hx, hsw0]

/-- The 3-qubit Fredkin (controlled-`SWAP`) gate: wire `0` is the control and wires `1, 2` are
swapped when wire `0` is `true` (`main.tex:649`). -/
noncomputable def gateFredkin : Gate 3 :=
  Gate.ofPerm fredkinPerm

/-- `gateFredkin` is an involution (`CSWAP² = 1`). -/
theorem gateFredkin_mul_self : gateFredkin * gateFredkin = 1 := by
  change Gate.ofPerm fredkinPerm * Gate.ofPerm fredkinPerm = 1
  rw [← gate_ofPerm_mul]
  convert gate_ofPerm_one
  ext x i
  change (if (if x 0 = true then x (Equiv.swap (1 : Fin 3) 2 0) else x 0) = true then
    (if x 0 = true then x (Equiv.swap (1 : Fin 3) 2 (Equiv.swap (1 : Fin 3) 2 i))
      else x (Equiv.swap (1 : Fin 3) 2 i))
    else if x 0 = true then x (Equiv.swap (1 : Fin 3) 2 i) else x i) = x i
  have hsw0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  by_cases hx : x 0 = true <;> simp [hx, hsw0]

/-! ### Placed gates on an `m`-qubit register -/

/-- Embedding of a single wire `w : Fin m`. -/
def wire1 {m : ℕ} (w : Fin m) : Fin 1 ↪ Fin m :=
  ⟨fun _ => w, fun i j _ => Subsingleton.elim i j⟩

/-- Embedding of two distinct wires `(p, q)`. -/
def wire2 {m : ℕ} (p q : Fin m) (hpq : p ≠ q) : Fin 2 ↪ Fin m :=
  ⟨fun i => if i = 0 then p else q, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Embedding of three pairwise distinct wires `(c, p, q)`. -/
def wire3 {m : ℕ} (c p q : Fin m) (hcp : c ≠ p) (hcq : c ≠ q) (hpq : p ≠ q) : Fin 3 ↪ Fin m :=
  ⟨fun i => if i = 0 then c else if i = 1 then p else q, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- A placed Pauli-X (`NOT`) gate on wire `w`. -/
noncomputable def placedNot {m : ℕ} (w : Fin m) : PlacedGate m :=
  ⟨1, Gate.not, wire1 w⟩

/-- A placed Hadamard gate on wire `w`. -/
noncomputable def placedHadamard {m : ℕ} (w : Fin m) : PlacedGate m :=
  ⟨1, Gate.hadamard, wire1 w⟩

/-- A placed `RX(φ)` gate on wire `w`. -/
noncomputable def placedRX {m : ℕ} (w : Fin m) (φ : ℝ) : PlacedGate m :=
  ⟨1, gateRX φ, wire1 w⟩

/-- A placed `SWAP` gate on distinct wires `(p, q)`. -/
noncomputable def placedSwap {m : ℕ} (p q : Fin m) (hpq : p ≠ q) : PlacedGate m :=
  ⟨2, gateSwap, wire2 p q hpq⟩

/-- A placed Fredkin (`CSWAP`) gate with control `c` and targets `(p, q)`. -/
noncomputable def placedFredkin {m : ℕ} (c p q : Fin m)
    (hcp : c ≠ p) (hcq : c ≠ q) (hpq : p ≠ q) : PlacedGate m :=
  ⟨3, gateFredkin, wire3 c p q hcp hcq hpq⟩

/-- Action of a placed `SWAP(p, q)` gate on a computational basis state `|x⟩`:
it swaps bits `p` and `q` (`main.tex:644`). -/
theorem placedSwap_eval_ket {m : ℕ} (p q : Fin m) (hpq : p ≠ q) (x : Fin m → Bool) :
    (placedSwap p q hpq).eval (ket x) = ket (x ∘ Equiv.swap p q) := by
  change (PlacedGate.mk 2 (Gate.ofPerm _) (wire2 p q hpq)).eval (ket x) = _
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hjp : j = p
  · subst hjp
    have hsw := splitEquiv_symm_apply_wire (wire2 j q hpq)
      ((Function.Involutive.toPerm (fun z i => z (Equiv.swap (0 : Fin 2) 1 i)) fun z => by
        funext i; simp) (x ∘ wire2 j q hpq))
      ((splitEquiv (wire2 j q hpq) x).2) 0
    have hw : (splitEquiv (wire2 j q hpq)).symm _ j = _ := hsw
    rw [hw]
    simp [Function.Involutive.toPerm, wire2]
    rfl
  · by_cases hjq : j = q
    · subst hjq
      have hsw := splitEquiv_symm_apply_wire (wire2 p j hpq)
        ((Function.Involutive.toPerm (fun z i => z (Equiv.swap (0 : Fin 2) 1 i)) fun z => by
          funext i; simp) (x ∘ wire2 p j hpq))
        ((splitEquiv (wire2 p j hpq) x).2) 1
      have hw : (splitEquiv (wire2 p j hpq)).symm _ j = _ := hsw
      rw [hw]
      simp [Function.Involutive.toPerm, wire2]
      rfl
    · have hnot : ¬ ∃ i : Fin 2, wire2 p q hpq i = j := by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hjp hi.symm
        · exact hjq hi.symm
      rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hjp hjq]

/-- A placed `SWAP` gate is an involution. -/
theorem placedSwap_matrix_mul_self {m : ℕ} (p q : Fin m) (hpq : p ≠ q) :
    (placedSwap p q hpq).matrix * (placedSwap p q hpq).matrix = 1 := by
  change place (wire2 p q hpq) gateSwap * place (wire2 p q hpq) gateSwap = 1
  rw [← map_mul, gateSwap_mul_self, map_one]

/-- Action of a placed `NOT` gate on wire `w`: it flips bit `w`. -/
theorem placedNot_eval_ket {m : ℕ} (w : Fin m) (x : Fin m → Bool) :
    (placedNot w).eval (ket x) = ket (Function.update x w !(x w)) := by
  change (PlacedGate.mk 1 (Gate.ofPerm _) (wire1 w)).eval (ket x) = _
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hjw : j = w
  · subst hjw
    have hsw := splitEquiv_symm_apply_wire (wire1 j)
      ((Function.Involutive.toPerm (fun z _ => !z 0) fun z => by
        funext i; fin_cases i; simp) (x ∘ wire1 j))
      ((splitEquiv (wire1 j) x).2) 0
    have hw : (splitEquiv (wire1 j)).symm _ j = _ := hsw
    rw [hw]
    simp [Function.Involutive.toPerm, wire1]
    rfl
  · have hnot : ¬ ∃ i : Fin 1, wire1 w i = j := by
      rintro ⟨i, hi⟩
      fin_cases i
      exact hjw hi.symm
    rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd,
      Function.update_of_ne hjw]

/-! ### Ancilla register `Qubits (m + 1)` and controlled unitaries -/

/-- The isometric embedding `|ψ⟩ ↦ |ψ⟩ ⊗ |a⟩` of `m` data qubits into `m + 1` qubits with
ancilla `Fin.last m` set to basis state `a : Bool`. -/
noncomputable def ancillaEmbed {m : ℕ} (a : Bool) : Qubits m →ₗ[ℂ] Qubits (m + 1) where
  toFun ψ := WithLp.toLp 2 fun y : Fin (m + 1) → Bool =>
    if y (Fin.last m) = a then ψ.ofLp (Fin.init y) else 0
  map_add' ψ₁ ψ₂ := by
    ext y
    by_cases hy : y (Fin.last m) = a <;> simp [hy]
  map_smul' c ψ := by
    ext y
    by_cases hy : y (Fin.last m) = a <;> simp [hy]

@[simp] theorem ancillaEmbed_apply {m : ℕ} (a : Bool) (ψ : Qubits m) (y : Fin (m + 1) → Bool) :
    (ancillaEmbed a ψ).ofLp y = if y (Fin.last m) = a then ψ.ofLp (Fin.init y) else 0 := by
  rfl

/-- `ancillaEmbed a` sends a data basis state `|x⟩` to `|Fin.snoc x a⟩`. -/
@[simp] theorem ancillaEmbed_ket {m : ℕ} (a : Bool) (x : Fin m → Bool) :
    ancillaEmbed a (ket x) = ket (Fin.snoc x a) := by
  ext y
  rw [ancillaEmbed_apply, ket_apply, ket_apply]
  have heq : y = Fin.snoc x a ↔ y (Fin.last m) = a ∧ Fin.init y = x := by
    constructor
    · intro h
      subst h
      exact ⟨by simp, by simp⟩
    · rintro ⟨hl, hi⟩
      rw [← Fin.snoc_init_self y, hi, hl]
  by_cases hy : y (Fin.last m) = a <;> simp [heq, hy]

/-- On `zeroBits m`, `ancillaEmbed false |0^m⟩ = |0^{m + 1}⟩`. -/
theorem ancillaEmbed_ket_zeroBits (m : ℕ) :
    ancillaEmbed false (ket (zeroBits m)) = ket (zeroBits (m + 1)) := by
  rw [ancillaEmbed_ket]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp

/-- Split a sum over `(Fin (m + 1) → Bool)` into data bits `Fin m → Bool` and ancilla bit `Bool`. -/
private theorem sum_fin_succ_bool {m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin m → Bool) → Bool → M) :
    (∑ z : Fin (m + 1) → Bool, f (Fin.init z) (z (Fin.last m))) =
      ∑ d : Fin m → Bool, ∑ b : Bool, f d b := by
  let eqv : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
    { toFun := fun z => (Fin.init z, z (Fin.last m))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun z => Fin.snoc_init_self z
      right_inv := fun p => by ext <;> simp }
  exact (Fintype.sum_equiv eqv (fun z => f (Fin.init z) (z (Fin.last m)))
    (fun p => f p.1 p.2) fun _ => rfl).trans (Fintype.sum_prod_type _)

/-- The controlled unitary `C(U)` on `m + 1` qubits with ancilla `Fin.last m` as control:
it acts as `I` when the ancilla is `0` (`false`) and as `U` on the `m` data qubits when the
ancilla is `1` (`true`) (`main.tex:579`). -/
noncomputable def controlledAncilla {m : ℕ} (U : unitaryGroup (Fin m → Bool) ℂ) :
    unitaryGroup (Fin (m + 1) → Bool) ℂ :=
  ⟨Matrix.of fun y x =>
      if y (Fin.last m) = x (Fin.last m) then
        if x (Fin.last m) then
          (U : Matrix _ _ ℂ) (Fin.init y) (Fin.init x)
        else if Fin.init y = Fin.init x then 1 else 0
      else 0, by
    let uMat : Matrix (Fin m → Bool) (Fin m → Bool) ℂ := U
    rw [Matrix.mem_unitaryGroup_iff]
    have hU : uMat * star uMat = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    change (∑ z : Fin (m + 1) → Bool,
          (if y (Fin.last m) = z (Fin.last m) then
            if z (Fin.last m) = true then uMat (Fin.init y) (Fin.init z)
            else if Fin.init y = Fin.init z then 1 else 0
          else 0) *
          star (if x (Fin.last m) = z (Fin.last m) then
            if z (Fin.last m) = true then uMat (Fin.init x) (Fin.init z)
            else if Fin.init x = Fin.init z then 1 else 0
          else 0)) = _
    rw [sum_fin_succ_bool fun d b =>
          (if y (Fin.last m) = b then
            if b = true then uMat (Fin.init y) d
            else if Fin.init y = d then 1 else 0
          else 0) *
          star (if x (Fin.last m) = b then
            if b = true then uMat (Fin.init x) d
            else if Fin.init x = d then 1 else 0
          else 0)]
    have hyx : (y = x) ↔ (y (Fin.last m) = x (Fin.last m) ∧ Fin.init y = Fin.init x) := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨hl, hi⟩; rw [← Fin.snoc_init_self y, ← Fin.snoc_init_self x, hl, hi]
    rw [if_congr hyx rfl rfl]
    cases hy0 : y (Fin.last m) <;> cases hx0 : x (Fin.last m)
    · simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, true_and]
      simp [eq_comm]
    · simp
    · simp
    · simp only [Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte, zero_mul, add_zero, true_and]
      have hEntry := congrFun (congrFun hU (Fin.init y)) (Fin.init x)
      rw [Matrix.mul_apply, Matrix.one_apply] at hEntry
      simpa [Matrix.star_apply] using hEntry⟩

@[simp] theorem controlledAncilla_apply {m : ℕ} (U : unitaryGroup (Fin m → Bool) ℂ)
    (y x : Fin (m + 1) → Bool) :
    (controlledAncilla U : Matrix _ _ ℂ) y x =
      if y (Fin.last m) = x (Fin.last m) then
        if x (Fin.last m) then (U : Matrix _ _ ℂ) (Fin.init y) (Fin.init x)
        else if Fin.init y = Fin.init x then 1 else 0
      else 0 := by
  rfl

/-- `C(U)` acts trivially when the ancilla is `0` (`false`). -/
@[simp] theorem controlledAncilla_eval_false {m : ℕ} (U : unitaryGroup (Fin m → Bool) ℂ)
    (ψ : Qubits m) :
    unitaryEquiv (controlledAncilla U) (ancillaEmbed false ψ) = ancillaEmbed false ψ := by
  let uMat : Matrix (Fin m → Bool) (Fin m → Bool) ℂ := U
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, ancillaEmbed_apply]
  change (∑ z : Fin (m + 1) → Bool,
      (if y (Fin.last m) = z (Fin.last m) then
        if z (Fin.last m) = true then uMat (Fin.init y) (Fin.init z)
        else if Fin.init y = Fin.init z then 1 else 0
      else 0) * (if z (Fin.last m) = false then ψ.ofLp (Fin.init z) else 0)) = _
  rw [sum_fin_succ_bool fun d b =>
      (if y (Fin.last m) = b then
        if b = true then uMat (Fin.init y) d
        else if Fin.init y = d then 1 else 0
      else 0) * (if b = false then ψ.ofLp d else 0)]
  cases hy : y (Fin.last m)
  · simp [eq_comm]
  · simp

/-- `C(U)` applies `U` to the data register when the ancilla is `1` (`true`). -/
@[simp] theorem controlledAncilla_eval_true {m : ℕ} (U : unitaryGroup (Fin m → Bool) ℂ)
    (ψ : Qubits m) :
    unitaryEquiv (controlledAncilla U) (ancillaEmbed true ψ) =
      ancillaEmbed true (unitaryEquiv U ψ) := by
  let uMat : Matrix (Fin m → Bool) (Fin m → Bool) ℂ := U
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, ancillaEmbed_apply]
  change (∑ z : Fin (m + 1) → Bool,
      (if y (Fin.last m) = z (Fin.last m) then
        if z (Fin.last m) = true then uMat (Fin.init y) (Fin.init z)
        else if Fin.init y = Fin.init z then 1 else 0
      else 0) * (if z (Fin.last m) = true then ψ.ofLp (Fin.init z) else 0)) = _
  rw [sum_fin_succ_bool fun d b =>
      (if y (Fin.last m) = b then
        if b = true then uMat (Fin.init y) d
        else if Fin.init y = d then 1 else 0
      else 0) * (if b = true then ψ.ofLp d else 0)]
  cases hy : y (Fin.last m)
  · simp
  · simp [uMat, unitaryEquiv_apply, mulVec, dotProduct]

/-- `controlledAncilla` is a group homomorphism: `C(1) = 1`. -/
@[simp] theorem controlledAncilla_one (m : ℕ) :
    controlledAncilla (1 : unitaryGroup (Fin m → Bool) ℂ) = 1 := by
  apply Subtype.ext
  ext y x
  simp only [controlledAncilla_apply, OneMemClass.coe_one, Matrix.one_apply]
  have hyx : (y = x) ↔ (y (Fin.last m) = x (Fin.last m) ∧ Fin.init y = Fin.init x) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨hl, hi⟩; rw [← Fin.snoc_init_self y, ← Fin.snoc_init_self x, hl, hi]
  by_cases h1 : y (Fin.last m) = x (Fin.last m)
  · cases hx : x (Fin.last m) <;> simp [hyx, h1, hx]
  · simp [hyx, h1]

/-- `controlledAncilla` is a group homomorphism: `C(U * V) = C(U) * C(V)` (`main.tex:649`). -/
theorem controlledAncilla_mul {m : ℕ} (U V : unitaryGroup (Fin m → Bool) ℂ) :
    controlledAncilla (U * V) = controlledAncilla U * controlledAncilla V := by
  apply Subtype.ext
  ext y x
  have hket :
      unitaryEquiv (controlledAncilla (U * V)) (ket x) =
        unitaryEquiv (controlledAncilla U * controlledAncilla V) (ket x) := by
    have hx : ket x = ancillaEmbed (x (Fin.last m)) (ket (Fin.init x)) := by
      rw [ancillaEmbed_ket, Fin.snoc_init_self]
    rw [hx, unitaryEquiv_mul]
    cases x (Fin.last m)
    · rw [controlledAncilla_eval_false, controlledAncilla_eval_false, controlledAncilla_eval_false]
    · rw [controlledAncilla_eval_true, controlledAncilla_eval_true, controlledAncilla_eval_true,
        unitaryEquiv_mul]
  have hy := congrArg (fun ψ : Qubits (m + 1) => ψ.ofLp y) hket
  simpa [unitaryEquiv_ket_ofLp] using hy

/-! ### Ancilla circuit implementation of `e^{-i θ U}` (Figure 3 / `main.tex:579`) -/

/-- Hadamard gate on the ancilla qubit `Fin.last m` acts on `|ψ⟩ ⊗ |a⟩` as
`(1 / √2) (|ψ⟩ ⊗ |0⟩ + (-1)^a |ψ⟩ ⊗ |1⟩)`. -/
theorem placedHadamard_ancilla_eval {m : ℕ} (a : Bool) (ψ : Qubits m) :
    (placedHadamard (Fin.last m)).eval (ancillaEmbed a ψ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ancillaEmbed false ψ + (if a then (-1 : ℂ) else 1) • ancillaEmbed true ψ) := by
  have hoff : ∀ (y x : Fin (m + 1) → Bool),
      (∀ j, (¬ ∃ i : Fin 1, wire1 (Fin.last m) i = j) → y j = x j) ↔ Fin.init y = Fin.init x := by
    intro y x
    constructor
    · intro h
      funext j
      exact h j.castSucc fun ⟨i, hi⟩ => Fin.castSucc_ne_last j hi.symm
    · intro h j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · intro hj
        exact absurd ⟨0, rfl⟩ hj
      · intro _
        exact congrFun h k
  ext y
  rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
  have hmat : ∀ z : Fin (m + 1) → Bool,
      ((placedHadamard (Fin.last m)).matrix : Matrix _ _ ℂ) y z =
        if Fin.init y = Fin.init z then
          (if y (Fin.last m) && z (Fin.last m) then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else 0 := by
    intro z
    rw [PlacedGate.matrix_apply]
    change (if ∀ j, (¬ ∃ i : Fin 1, wire1 (Fin.last m) i = j) → y j = z j then
        (Gate.hadamard : Matrix _ _ ℂ) (y ∘ wire1 (Fin.last m)) (z ∘ wire1 (Fin.last m))
      else 0) = _
    rw [if_congr (hoff y z) rfl rfl, Gate.hadamard_apply]
    rfl
  simp_rw [hmat, ancillaEmbed_apply]
  rw [sum_fin_succ_bool fun d b =>
      (if Fin.init y = d then
        (if y (Fin.last m) && b then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0) * (if b = a then ψ.ofLp d else 0)]
  have hcollapse :
      (∑ d : Fin m → Bool, ∑ b : Bool,
        (if Fin.init y = d then
          (if y (Fin.last m) && b then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else 0) * (if b = a then ψ.ofLp d else 0)) =
      (if y (Fin.last m) && a then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ψ.ofLp (Fin.init y) := by
    rw [Finset.sum_eq_single (Fin.init y)]
    · cases a <;> simp
    · intro d _ hd
      have hd' : Fin.init y ≠ d := Ne.symm hd
      simp [hd']
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  rw [hcollapse]
  cases hy : y (Fin.last m) <;> cases a <;> simp [hy]

/-- `RX(2 θ)` on the ancilla qubit `Fin.last m` maps `|ψ⟩ ⊗ |a⟩` to
`cos(θ) (|ψ⟩ ⊗ |a⟩) - i sin(θ) (|ψ⟩ ⊗ |¬a⟩)`. -/
theorem placedRX_ancilla_eval {m : ℕ} (θ : ℝ) (a : Bool) (ψ : Qubits m) :
    (placedRX (Fin.last m) (2 * θ)).eval (ancillaEmbed a ψ) =
      (Real.cos θ : ℂ) • ancillaEmbed a ψ -
        (Complex.I * (Real.sin θ : ℂ)) • ancillaEmbed (!a) ψ := by
  have hoff : ∀ (y x : Fin (m + 1) → Bool),
      (∀ j, (¬ ∃ i : Fin 1, wire1 (Fin.last m) i = j) → y j = x j) ↔ Fin.init y = Fin.init x := by
    intro y x
    constructor
    · intro h
      funext j
      exact h j.castSucc fun ⟨i, hi⟩ => Fin.castSucc_ne_last j hi.symm
    · intro h j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · intro hj
        exact absurd ⟨0, rfl⟩ hj
      · intro _
        exact congrFun h k
  have hnot_apply : ∀ b₁ b₂ : Bool,
      (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b₁) (fun _ => b₂) =
        if b₁ = !b₂ then 1 else 0 := by
    intro b₁ b₂
    have hnot_eq : Gate.not = Gate.ofPerm
        (Function.Involutive.toPerm (fun x _ => !x 0) fun x => by funext i; fin_cases i; simp) :=
      rfl
    rw [hnot_eq, Gate.ofPerm_apply]
    have hiff : ((fun _ : Fin 1 => b₁) = fun _ => !b₂) ↔ b₁ = !b₂ :=
      ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
    exact if_congr hiff rfl rfl
  ext y
  rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
  have hmat : ∀ z : Fin (m + 1) → Bool,
      ((placedRX (Fin.last m) (2 * θ)).matrix : Matrix _ _ ℂ) y z =
        if Fin.init y = Fin.init z then
          (Real.cos θ : ℂ) * (if y (Fin.last m) = z (Fin.last m) then 1 else 0) -
            (Complex.I * (Real.sin θ : ℂ)) * (if y (Fin.last m) = !(z (Fin.last m)) then 1 else 0)
        else 0 := by
    intro z
    rw [PlacedGate.matrix_apply]
    change (if ∀ j, (¬ ∃ i : Fin 1, wire1 (Fin.last m) i = j) → y j = z j then
        (gateRX (2 * θ) : Matrix _ _ ℂ) (y ∘ wire1 (Fin.last m)) (z ∘ wire1 (Fin.last m))
      else 0) = _
    rw [if_congr (hoff y z) rfl rfl, gateRX_two_mul_coe]
    have h1 : (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (y ∘ wire1 (Fin.last m)) (z ∘ wire1 (Fin.last m)) =
        if y (Fin.last m) = z (Fin.last m) then 1 else 0 := by
      rw [Matrix.one_apply]
      have hiff : (y ∘ wire1 (Fin.last m) = z ∘ wire1 (Fin.last m)) ↔
          y (Fin.last m) = z (Fin.last m) :=
        ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
      exact if_congr hiff rfl rfl
    have h2 : (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (y ∘ wire1 (Fin.last m)) (z ∘ wire1 (Fin.last m)) =
        if y (Fin.last m) = !(z (Fin.last m)) then 1 else 0 :=
      hnot_apply (y (Fin.last m)) (z (Fin.last m))
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h1, h2]
  simp_rw [hmat, ancillaEmbed_apply]
  rw [sum_fin_succ_bool fun d b =>
      (if Fin.init y = d then
        (Real.cos θ : ℂ) * (if y (Fin.last m) = b then 1 else 0) -
          (Complex.I * (Real.sin θ : ℂ)) * (if y (Fin.last m) = !b then 1 else 0)
      else 0) * (if b = a then ψ.ofLp d else 0)]
  have hcollapse :
      (∑ d : Fin m → Bool, ∑ b : Bool,
        (if Fin.init y = d then
          (Real.cos θ : ℂ) * (if y (Fin.last m) = b then 1 else 0) -
            (Complex.I * (Real.sin θ : ℂ)) * (if y (Fin.last m) = !b then 1 else 0)
        else 0) * (if b = a then ψ.ofLp d else 0)) =
      ((Real.cos θ : ℂ) * (if y (Fin.last m) = a then 1 else 0) -
        (Complex.I * (Real.sin θ : ℂ)) * (if y (Fin.last m) = !a then 1 else 0)) *
        ψ.ofLp (Fin.init y) := by
    rw [Finset.sum_eq_single (Fin.init y)]
    · cases a <;> simp
    · intro d _ hd
      have hd' : Fin.init y ≠ d := Ne.symm hd
      simp [hd']
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  rw [hcollapse]
  cases hy : y (Fin.last m) <;> cases a <;> simp [hy]

/-- **Ancilla circuit identity (`main.tex:579`, `figure:ImplementationOfExponentiatedInvolution`,
`main.tex:611-621`):**
for any involutory unitary `U` on `m` qubits (`U² = 1`), any `θ ∈ ℝ`, and any state `ψ : Qubits m`,
`((H ⊗ 1) · C(U) · (RX(2θ) ⊗ 1) · C(U) · (H ⊗ 1)) (|ψ⟩ ⊗ |0⟩) = (e^{-i θ U} |ψ⟩) ⊗ |0⟩`. -/
theorem ancilla_exp_involution_identity {m : ℕ} (U : unitaryGroup (Fin m → Bool) ℂ)
    (hU : U * U = 1) (θ : ℝ) (ψ : Qubits m) :
    unitaryEquiv
      ((placedHadamard (Fin.last m)).matrix * controlledAncilla U *
        (placedRX (Fin.last m) (2 * θ)).matrix * controlledAncilla U *
        (placedHadamard (Fin.last m)).matrix)
      (ancillaEmbed false ψ) =
    ancillaEmbed false (unitaryEquiv (expInvolution U hU θ) ψ) := by
  have hUψ : unitaryEquiv U (unitaryEquiv U ψ) = ψ := by
    rw [← unitaryEquiv_mul, hU, unitaryEquiv_one]
  have hinv_sqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    norm_num
  -- Step 1: apply H on ancilla
  simp only [unitaryEquiv_mul]
  change (placedHadamard (Fin.last m)).eval
    (unitaryEquiv (controlledAncilla U)
      ((placedRX (Fin.last m) (2 * θ)).eval
        (unitaryEquiv (controlledAncilla U)
          ((placedHadamard (Fin.last m)).eval (ancillaEmbed false ψ))))) = _
  rw [placedHadamard_ancilla_eval]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
  -- Step 2: apply first C(U)
  rw [map_smul, map_add, controlledAncilla_eval_false, controlledAncilla_eval_true]
  -- Step 3: apply RX(2θ) on ancilla
  rw [map_smul, map_add, placedRX_ancilla_eval, placedRX_ancilla_eval]
  simp only [Bool.not_false, Bool.not_true]
  -- Step 4: apply second C(U) and simplify using U² = 1
  set φ : Qubits m := unitaryEquiv (expInvolution U hU θ) ψ
  have hstep4 :
      unitaryEquiv (controlledAncilla U)
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          ((Real.cos θ : ℂ) • ancillaEmbed false ψ -
              (Complex.I * (Real.sin θ : ℂ)) • ancillaEmbed true ψ +
            ((Real.cos θ : ℂ) • ancillaEmbed true (unitaryEquiv U ψ) -
              (Complex.I * (Real.sin θ : ℂ)) • ancillaEmbed false (unitaryEquiv U ψ)))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ancillaEmbed false φ + ancillaEmbed true φ) := by
    simp only [map_smul, map_add, map_sub, controlledAncilla_eval_false,
      controlledAncilla_eval_true, hUψ]
    congr 1
    have hφ : φ = (Real.cos θ : ℂ) • ψ - (Complex.I * (Real.sin θ : ℂ)) • unitaryEquiv U ψ :=
      unitaryEquiv_expInvolution U hU θ ψ
    rw [hφ, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul]
    abel
  rw [hstep4]
  -- Step 5: apply final H on ancilla
  rw [map_smul, map_add, placedHadamard_ancilla_eval, placedHadamard_ancilla_eval]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul]
  rw [← smul_add, smul_smul, hinv_sqrt]
  ext y
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_neg, Pi.smul_apply, Pi.add_apply,
    Pi.neg_apply, smul_eq_mul]
  ring

/-- Concrete 1-ancilla gate-level circuit implementing `e^{-i θ U}` given a circuit `C_U`
implementing `C(U)` (`figure:ImplementationOfExponentiatedInvolution`, `main.tex:611-621`). -/
noncomputable def ancillaExpCircuit (m : ℕ) (C_U : Circuit (m + 1)) (θ : ℝ) : Circuit (m + 1) :=
  [placedHadamard (Fin.last m)] ++ C_U ++ [placedRX (Fin.last m) (2 * θ)] ++ C_U ++
    [placedHadamard (Fin.last m)]

/-- Evaluating `ancillaExpCircuit m C_U θ` on `|ψ⟩ ⊗ |0⟩` yields `(e^{-i θ U} |ψ⟩) ⊗ |0⟩`. -/
theorem ancillaExpCircuit_eval {m : ℕ} (U : unitaryGroup (Fin m → Bool) ℂ) (hU : U * U = 1)
    (C_U : Circuit (m + 1)) (hCU : C_U.matrix = controlledAncilla U) (θ : ℝ) (ψ : Qubits m) :
    (ancillaExpCircuit m C_U θ).eval (ancillaEmbed false ψ) =
      ancillaEmbed false (unitaryEquiv (expInvolution U hU θ) ψ) := by
  have hmat :
      (ancillaExpCircuit m C_U θ).matrix =
        (placedHadamard (Fin.last m)).matrix * controlledAncilla U *
          (placedRX (Fin.last m) (2 * θ)).matrix * controlledAncilla U *
          (placedHadamard (Fin.last m)).matrix := by
    simp [ancillaExpCircuit, hCU, mul_assoc]
  rw [Circuit.eval, hmat]
  exact ancilla_exp_involution_identity U hU θ ψ

/-- A placed Fredkin gate with control `Fin.last m` and data targets `p.castSucc, q.castSucc`
equals `C(SWAP_{p, q})` (`main.tex:649`). -/
theorem placedFredkin_matrix_eq_controlledAncilla {m : ℕ} (p q : Fin m) (hpq : p ≠ q) :
    (placedFredkin (Fin.last m) p.castSucc q.castSucc
        (Fin.castSucc_ne_last p).symm (Fin.castSucc_ne_last q).symm
        (fun h => hpq (Fin.castSucc_injective m h))).matrix =
      controlledAncilla (placedSwap p q hpq).matrix := by
  apply Subtype.ext
  ext y x
  have hket :
      (placedFredkin (Fin.last m) p.castSucc q.castSucc
          (Fin.castSucc_ne_last p).symm (Fin.castSucc_ne_last q).symm
          (fun h => hpq (Fin.castSucc_injective m h))).eval (ket x) =
        unitaryEquiv (controlledAncilla (placedSwap p q hpq).matrix) (ket x) := by
    have hL :
        (placedFredkin (Fin.last m) p.castSucc q.castSucc
            (Fin.castSucc_ne_last p).symm (Fin.castSucc_ne_last q).symm
            (fun h => hpq (Fin.castSucc_injective m h))).eval (ket x) =
          ket (if x (Fin.last m) then
              Fin.snoc (Fin.init x ∘ Equiv.swap p q) true
            else x) := by
      let A := wire3 (Fin.last m) p.castSucc q.castSucc
        (Fin.castSucc_ne_last p).symm (Fin.castSucc_ne_last q).symm
        (fun h => hpq (Fin.castSucc_injective m h))
      change (PlacedGate.mk 3 (Gate.ofPerm fredkinPerm) A).eval (ket x) = _
      rw [PlacedGate.eval_ofPerm_ket]
      congr 1
      funext j
      have hA0 : A 0 = Fin.last m := rfl
      have hA1 : A 1 = p.castSucc := rfl
      have hA2 : A 2 = q.castSucc := rfl
      have hsw0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
      have hsw1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
      have hsw2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
      refine Fin.lastCases ?_ (fun k => ?_) j
      · have hwire := splitEquiv_symm_apply_wire A (fredkinPerm (x ∘ A)) ((splitEquiv A x).2) 0
        rw [hA0] at hwire
        rw [hwire]
        change (if x (A 0) = true then x (A (Equiv.swap (1 : Fin 3) 2 0)) else x (A 0)) = _
        rw [hsw0, hA0]
        cases hx : x (Fin.last m) <;> simp [hx]
      · by_cases hkp : k = p
        · subst hkp
          have hwire := splitEquiv_symm_apply_wire A (fredkinPerm (x ∘ A)) ((splitEquiv A x).2) 1
          rw [hA1] at hwire
          rw [hwire]
          change (if x (A 0) = true then x (A (Equiv.swap (1 : Fin 3) 2 1)) else x (A 1)) = _
          rw [hsw1, hA0, hA1, hA2]
          cases hx : x (Fin.last m)
          · simp
          · simp [Fin.init]
        · by_cases hkq : k = q
          · subst hkq
            have hwire := splitEquiv_symm_apply_wire A (fredkinPerm (x ∘ A)) ((splitEquiv A x).2) 2
            rw [hA2] at hwire
            rw [hwire]
            change (if x (A 0) = true then x (A (Equiv.swap (1 : Fin 3) 2 2)) else x (A 2)) = _
            rw [hsw2, hA0, hA1, hA2]
            cases hx : x (Fin.last m)
            · simp
            · simp [Fin.init]
          · have hnot : ¬ ∃ i : Fin 3, A i = k.castSucc := by
              rintro ⟨i, hi⟩
              fin_cases i
              · exact Fin.castSucc_ne_last k hi.symm
              · exact hkp (Fin.castSucc_injective m hi.symm)
              · exact hkq (Fin.castSucc_injective m hi.symm)
            rw [splitEquiv_symm_apply_of_not _ _ _ k.castSucc hnot, splitEquiv_apply_snd]
            cases hx : x (Fin.last m)
            · simp
            · simp [Fin.init, Equiv.swap_apply_of_ne_of_ne hkp hkq]
    rw [hL]
    have hx_split : ket x = ancillaEmbed (x (Fin.last m)) (ket (Fin.init x)) := by
      rw [ancillaEmbed_ket, Fin.snoc_init_self]
    rw [hx_split]
    cases hx : x (Fin.last m)
    · rw [controlledAncilla_eval_false, ancillaEmbed_ket, ← hx, Fin.snoc_init_self]
      simp [hx]
    · simp only [↓reduceIte, controlledAncilla_eval_true]
      change ket (Fin.snoc (Fin.init x ∘ Equiv.swap p q) true) =
        ancillaEmbed true ((placedSwap p q hpq).eval (ket (Fin.init x)))
      rw [placedSwap_eval_ket, ancillaEmbed_ket]
  have hy := congrArg (fun ψ : Qubits (m + 1) => ψ.ofLp y) hket
  simpa [PlacedGate.eval_ket_apply, unitaryEquiv_ket_ofLp] using hy

/-! ### Pauli-X preparation circuit and star-augmented nearest-neighbour architecture -/

/-- Explicit gate-level Pauli-X state preparation circuit on `m + 1` qubits (placing single-qubit
`NOT` gates on the data wires `i.castSucc` where `x i = true`, `main.tex:571`). -/
noncomputable def pauliXPrepCircuit {m : ℕ} (x : Fin m → Bool) : Circuit (m + 1) :=
  ((List.finRange m).filter fun i => x i).map fun i => placedNot i.castSucc

/-- The Pauli-X state preparation circuit uses exactly `hammingWeight x` single-qubit `X` gates
(`main.tex:595-596`). -/
theorem pauliXPrepCircuit_length {m : ℕ} (x : Fin m → Bool) :
    (pauliXPrepCircuit x).length = hammingWeight x := by
  rw [pauliXPrepCircuit, List.length_map, hammingWeight_eq_card_filter, ← Finset.length_toList]
  have hnodup : ((List.finRange m).filter fun i => x i).Nodup :=
    (List.nodup_finRange m).filter _
  rw [← List.toFinset_card_of_nodup hnodup, ← Finset.length_toList]
  congr 2
  ext i
  simp

/-- Evaluating `pauliXPrepCircuit x` on `|0^{m + 1}⟩` prepares `|x⟩ ⊗ |0⟩` (`main.tex:571`). -/
theorem pauliXPrepCircuit_eval {m : ℕ} (x : Fin m → Bool) :
    (pauliXPrepCircuit x).eval (ket (zeroBits (m + 1))) = ancillaEmbed false (ket x) := by
  have hfold : ∀ (l : List (Fin m)) (_hl : l.Nodup) (y : Fin (m + 1) → Bool),
      Circuit.eval (l.map fun i => placedNot i.castSucc) (ket y) =
        ket (fun j => if ∃ i ∈ l, i.castSucc = j then !(y j) else y j) := by
    intro l
    induction l with
    | nil =>
      intro _ y
      simp
    | cons a l ih =>
      intro hl y
      rw [List.nodup_cons] at hl
      rw [List.map_cons, Circuit.eval_cons, placedNot_eval_ket, ih hl.2]
      congr 1
      funext j
      by_cases hja : j = a.castSucc
      · subst hja
        have hnot : ¬ ∃ i ∈ l, i.castSucc = a.castSucc := by
          rintro ⟨i, hil, hi⟩
          exact hl.1 (Fin.castSucc_injective m hi ▸ hil)
        have hmem : ∃ i ∈ a :: l, i.castSucc = a.castSucc := ⟨a, List.mem_cons_self, rfl⟩
        simp only [hnot, hmem, ↓reduceIte, Function.update_self]
      · have hiff : (∃ i ∈ a :: l, i.castSucc = j) ↔ (∃ i ∈ l, i.castSucc = j) := by
          constructor
          · rintro ⟨i, hi, heq⟩
            rcases List.mem_cons.mp hi with rfl | hil
            · exact absurd heq.symm hja
            · exact ⟨i, hil, heq⟩
          · rintro ⟨i, hil, heq⟩
            exact ⟨i, List.mem_cons_of_mem a hil, heq⟩
        rw [if_congr hiff rfl rfl, Function.update_of_ne hja]
  have hnodup : ((List.finRange m).filter fun i => x i).Nodup :=
    (List.nodup_finRange m).filter _
  rw [pauliXPrepCircuit, hfold _ hnodup, ancillaEmbed_ket]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · have hnot : ¬ ∃ i ∈ (List.finRange m).filter fun i => x i, i.castSucc = Fin.last m := by
      rintro ⟨i, _, hi⟩
      exact Fin.castSucc_ne_last i hi
    simp only [hnot, ↓reduceIte, Fin.snoc_last, zeroBits_apply]
  · have hmem : (∃ i ∈ (List.finRange m).filter fun i => x i, i.castSucc = k.castSucc) ↔
        x k = true := by
      constructor
      · rintro ⟨i, hi, heq⟩
        rw [List.mem_filter] at hi
        have hik : i = k := Fin.castSucc_injective m heq
        exact hik ▸ hi.2
      · intro hxk
        exact ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, hxk⟩, rfl⟩
    rw [if_congr hmem rfl rfl]
    cases hxk : x k <;> simp [hxk]

/-- **Star-augmented nearest-neighbour architecture (`figure:Connectivity`, `main.tex:651-687`):**
`m` data qubits `0, …, m - 1` aligned on a nearest-neighbour chain, plus one ancilla qubit
`Fin.last m` connected to all `m` data qubits. -/
def starAugmentedChain (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v :=
    (u = Fin.last m ∧ v ≠ Fin.last m) ∨
    (v = Fin.last m ∧ u ≠ Fin.last m) ∨
    (u ≠ Fin.last m ∧ v ≠ Fin.last m ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val))
  symm := ⟨fun u v h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h2, h1, h3.symm⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, h3 | h3⟩
    · exact h2 h1
    · exact h2 h1
    · omega
    · omega⟩

/-- A quantum circuit `C : Circuit n` respects hardware connectivity graph `G` if every multi-qubit
gate acts only on pairwise adjacent qubits in `G`. -/
def RespectsArch {n : ℕ} (G : SimpleGraph (Fin n)) (C : Circuit n) : Prop :=
  ∀ g ∈ C, ∀ i j : Fin g.arity, i ≠ j → G.Adj (g.wires i) (g.wires j)

/-- Characterization of `RespectsArch`. -/
theorem respectsArch_iff {n : ℕ} {G : SimpleGraph (Fin n)} {C : Circuit n} :
    RespectsArch G C ↔
      ∀ g ∈ C, ∀ i j : Fin g.arity, i ≠ j → G.Adj (g.wires i) (g.wires j) :=
  Iff.rfl

@[simp] theorem respectsArch_nil {n : ℕ} (G : SimpleGraph (Fin n)) :
    RespectsArch G [] := fun _ h => absurd h (List.not_mem_nil)

@[simp] theorem respectsArch_append {n : ℕ} {G : SimpleGraph (Fin n)} {C D : Circuit n} :
    RespectsArch G (C ++ D) ↔ RespectsArch G C ∧ RespectsArch G D := by
  simp only [RespectsArch, List.mem_append]
  exact ⟨fun h => ⟨fun g hg => h g (Or.inl hg), fun g hg => h g (Or.inr hg)⟩,
    fun ⟨hC, hD⟩ g hg => hg.elim (hC g) (hD g)⟩

/-- Any single-qubit gate respects every connectivity graph. -/
theorem respectsArch_singleton_arity_one {n : ℕ} (G : SimpleGraph (Fin n)) (g : PlacedGate n)
    (h1 : g.arity = 1) :
    RespectsArch G [g] := by
  intro g' hg' i j hij
  rw [List.mem_singleton] at hg'
  subst hg'
  exact absurd (Fin.ext (by omega)) hij

/-- `pauliXPrepCircuit x` consists solely of single-qubit `X` gates, so it respects every
connectivity graph. -/
theorem pauliXPrepCircuit_respectsArch {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    (x : Fin m → Bool) :
    RespectsArch G (pauliXPrepCircuit x) := by
  intro g hg i j hij
  rw [pauliXPrepCircuit, List.mem_map] at hg
  obtain ⟨k, _, rfl⟩ := hg
  exact respectsArch_singleton_arity_one G (placedNot k.castSucc) rfl
    (placedNot k.castSucc) (List.mem_singleton_self _) i j hij

/-- A Fredkin (`CSWAP`) gate controlled by the ancilla `Fin.last m` on two nearest-neighbour data
qubits `(q, q + 1)` respects `starAugmentedChain m` (`figure:Connectivity`, `main.tex:649-687`). -/
theorem placedFredkin_adj_respectsArch {m : ℕ} (q : Fin (m - 1)) :
    RespectsArch (starAugmentedChain m)
      [placedFredkin (Fin.last m)
        (⟨q.val, by omega⟩ : Fin m).castSucc
        (⟨q.val + 1, by omega⟩ : Fin m).castSucc
        (Fin.castSucc_ne_last _).symm
        (Fin.castSucc_ne_last _).symm
        (fun h => by
          have := congrArg Fin.val (Fin.castSucc_injective m h)
          dsimp at this; omega)] := by
  intro g hg i j hij
  rw [List.mem_singleton] at hg
  subst hg
  have hne1 : (⟨q.val, by omega⟩ : Fin m).castSucc ≠ Fin.last m := Fin.castSucc_ne_last _
  have hne2 : (⟨q.val + 1, by omega⟩ : Fin m).castSucc ≠ Fin.last m := Fin.castSucc_ne_last _
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact Or.inl ⟨rfl, hne1⟩
  · exact Or.inl ⟨rfl, hne2⟩
  · exact Or.inr (Or.inl ⟨rfl, hne1⟩)
  · exact absurd rfl hij
  · exact Or.inr (Or.inr ⟨hne1, hne2, Or.inl rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, hne2⟩)
  · exact Or.inr (Or.inr ⟨hne2, hne1, Or.inr rfl⟩)
  · exact absurd rfl hij

/-- If `C_U` respects `G`, then `ancillaExpCircuit m C_U θ` also respects `G`. -/
theorem ancillaExpCircuit_respectsArch {m : ℕ} {G : SimpleGraph (Fin (m + 1))}
    {C_U : Circuit (m + 1)} (hC : RespectsArch G C_U) (θ : ℝ) :
    RespectsArch G (ancillaExpCircuit m C_U θ) := by
  simp only [ancillaExpCircuit, respectsArch_append]
  exact ⟨⟨⟨⟨respectsArch_singleton_arity_one G _ rfl, hC⟩,
    respectsArch_singleton_arity_one G _ rfl⟩, hC⟩,
    respectsArch_singleton_arity_one G _ rfl⟩

end Papers.arxiv_2604_24297
