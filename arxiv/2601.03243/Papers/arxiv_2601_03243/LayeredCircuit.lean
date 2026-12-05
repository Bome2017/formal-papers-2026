module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, Kewen Wu,
   "$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)",
   arXiv:2601.03243, https://arxiv.org/abs/2601.03243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.Input

/-!
# Layered Quantum Circuits

This module defines layered quantum circuits on `n` qubits (`LayeredCircuit n`) whose layers
consist of `Cslib.Quantum.PlacedGate`s operating on pairwise disjoint sets of qubits
(`arXiv:2601.03243`, §2). It provides depth, gate count, total size (gates plus qubits),
sequential composition (`comp`, `concat`, `iterate`), adjoint (`dagger`), wire embedding
(`mapWires`), and parallel composition (`parTwo`, `parallel`) together with the proof that
parallel execution of disjoint circuits has the same unitary action as sequential execution.

## Main definitions

* `Papers.arxiv_2601_03243.PlacedGateDisjoint`: two placed gates act on disjoint wires.
* `Papers.arxiv_2601_03243.LayeredCircuit`: layered quantum circuit with disjoint layers.
* `Papers.arxiv_2601_03243.LayeredCircuit.comp`, `dagger`, `mapWires`, `parTwo`, `parallel`.

## Main results

* `Papers.arxiv_2601_03243.PlacedGate.matrix_mul_comm_of_disjoint`: placed gates on disjoint
  qubits commute.
* `Papers.arxiv_2601_03243.LayeredCircuit.eval_parallel`: parallel composition matches
  sequential composition while taking the maximum depth.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Finset

/-! ### Disjointness and Commutativity of Placed Gates -/

/-- Two placed gates on an `n`-qubit register act on disjoint sets of qubits. -/
def PlacedGateDisjoint {n : ℕ} (g₁ g₂ : PlacedGate n) : Prop :=
  ∀ i j, g₁.wires i ≠ g₂.wires j

theorem PlacedGateDisjoint.symm {n : ℕ} {g₁ g₂ : PlacedGate n} (h : PlacedGateDisjoint g₁ g₂) :
    PlacedGateDisjoint g₂ g₁ :=
  fun i j hij => h j i hij.symm

theorem placedGateDisjoint_iff {n : ℕ} {g₁ g₂ : PlacedGate n} :
    PlacedGateDisjoint g₁ g₂ ↔ ∀ i j, g₁.wires i ≠ g₂.wires j :=
  Iff.rfl

/-- Entry formula for the product of two disjoint placed gates. -/
private theorem placedGate_mul_apply_of_disjoint {n : ℕ} {g₁ g₂ : PlacedGate n}
    (h : PlacedGateDisjoint g₁ g₂) (y x : Fin n → Bool) :
    ((g₁.matrix * g₂.matrix : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) y x =
      if ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j then
        (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (x ∘ g₁.wires) *
          (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (x ∘ g₂.wires)
      else 0 := by
  classical
  simp only [Submonoid.coe_mul, Matrix.mul_apply, PlacedGate.matrix_apply]
  let z₀ : Fin n → Bool := fun j => if ∃ i, g₁.wires i = j then x j else y j
  rw [Finset.sum_eq_single z₀]
  · have h1 : ∀ j, (¬∃ i, g₁.wires i = j) → y j = z₀ j := fun j hj => by
      simp only [z₀, hj, ↓reduceIte]
    have h2 : (∀ j, (¬∃ i, g₂.wires i = j) → z₀ j = x j) ↔
        ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j := by
      constructor
      · intro hz j hj1 hj2
        have := hz j hj2
        simp only [z₀, hj1, ↓reduceIte] at this
        exact this
      · intro hyx j hj2
        dsimp only [z₀]
        split_ifs with hj1
        · rfl
        · exact hyx j hj1 hj2
    have hz1 : z₀ ∘ g₁.wires = x ∘ g₁.wires := funext fun i => by
      dsimp only [Function.comp_apply, z₀]
      exact ite_eq_left ⟨i, rfl⟩
    have hz2 : z₀ ∘ g₂.wires = y ∘ g₂.wires := funext fun k => by
      dsimp only [Function.comp_apply, z₀]
      exact ite_eq_right fun ⟨i, hi⟩ => h i k hi
    rw [ite_eq_left h1, if_congr h2 rfl rfl, hz1, hz2]
    split_ifs <;> simp
  · intro z _ hz
    split_ifs with h1 h2
    · exfalso
      apply hz
      funext j
      dsimp only [z₀]
      split_ifs with hj1
      · obtain ⟨i, rfl⟩ := hj1
        exact h2 (g₁.wires i) fun ⟨k, hk⟩ => h i k hk.symm
      · exact (h1 j hj1).symm
    · simp
    · simp
    · simp
  · intro hmem; exact absurd (Finset.mem_univ z₀) hmem

/-- Two placed gates on disjoint qubits commute at the matrix level. -/
theorem PlacedGate.matrix_mul_comm_of_disjoint {n : ℕ} {g₁ g₂ : PlacedGate n}
    (h : PlacedGateDisjoint g₁ g₂) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  apply Subtype.ext
  ext y x
  rw [placedGate_mul_apply_of_disjoint h, placedGate_mul_apply_of_disjoint h.symm]
  have hiff : (∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j) ↔
      (∀ j, (¬∃ i, g₂.wires i = j) → (¬∃ i, g₁.wires i = j) → y j = x j) :=
    ⟨fun H j h2 h1 => H j h1 h2, fun H j h1 h2 => H j h2 h1⟩
  rw [if_congr hiff (mul_comm _ _) rfl]

/-- Two circuits acting on disjoint wires commute at the matrix level. -/
theorem circuit_matrix_mul_comm_of_disjoint {n : ℕ} {C₁ C₂ : Quantum.Circuit n}
    (h : ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, PlacedGateDisjoint g₁ g₂) :
    Quantum.Circuit.matrix C₁ * Quantum.Circuit.matrix C₂ =
      Quantum.Circuit.matrix C₂ * Quantum.Circuit.matrix C₁ := by
  induction C₁ with
  | nil => simp
  | cons g₁ C₁ ih =>
    have h₁ : ∀ g₂ ∈ C₂, PlacedGateDisjoint g₁ g₂ :=
      fun g₂ hg₂ => h g₁ List.mem_cons_self g₂ hg₂
    have hcomm_g : g₁.matrix * Quantum.Circuit.matrix C₂ =
        Quantum.Circuit.matrix C₂ * g₁.matrix := by
      clear ih h C₁
      induction C₂ with
      | nil => simp
      | cons g₂ C₂ ih₂ =>
        simp only [Quantum.Circuit.matrix_cons]
        have hg := PlacedGate.matrix_mul_comm_of_disjoint (h₁ g₂ List.mem_cons_self)
        have hC := ih₂ (fun g hg => h₁ g (List.mem_cons_of_mem _ hg))
        calc g₁.matrix * (Quantum.Circuit.matrix C₂ * g₂.matrix)
            = (g₁.matrix * Quantum.Circuit.matrix C₂) * g₂.matrix := (mul_assoc _ _ _).symm
          _ = (Quantum.Circuit.matrix C₂ * g₁.matrix) * g₂.matrix := by rw [hC]
          _ = Quantum.Circuit.matrix C₂ * (g₁.matrix * g₂.matrix) := mul_assoc _ _ _
          _ = Quantum.Circuit.matrix C₂ * (g₂.matrix * g₁.matrix) := by rw [hg]
          _ = Quantum.Circuit.matrix C₂ * g₂.matrix * g₁.matrix := (mul_assoc _ _ _).symm
    have ih' := ih (fun g hg g₂ hg₂ => h g (List.mem_cons_of_mem _ hg) g₂ hg₂)
    simp only [Quantum.Circuit.matrix_cons]
    calc Quantum.Circuit.matrix C₁ * g₁.matrix * Quantum.Circuit.matrix C₂
        = Quantum.Circuit.matrix C₁ * (g₁.matrix * Quantum.Circuit.matrix C₂) := mul_assoc _ _ _
      _ = Quantum.Circuit.matrix C₁ * (Quantum.Circuit.matrix C₂ * g₁.matrix) := by rw [hcomm_g]
      _ = (Quantum.Circuit.matrix C₁ * Quantum.Circuit.matrix C₂) * g₁.matrix :=
          (mul_assoc _ _ _).symm
      _ = (Quantum.Circuit.matrix C₂ * Quantum.Circuit.matrix C₁) * g₁.matrix := by rw [ih']
      _ = Quantum.Circuit.matrix C₂ * (Quantum.Circuit.matrix C₁ * g₁.matrix) := mul_assoc _ _ _

/-! ### Layered Quantum Circuits -/

/-- A **layered quantum circuit** on `n` qubits: a sequence of layers, each consisting of placed
gates operating on pairwise disjoint sets of qubits (arXiv:2601.03243, §2). -/
@[ext]
structure LayeredCircuit (n : ℕ) where
  /-- The layers of the circuit, applied in order from first to last. -/
  layers : List (List (PlacedGate n))
  /-- Gates within every layer act on pairwise disjoint qubits. -/
  disjoint : ∀ L ∈ layers, L.Pairwise PlacedGateDisjoint

namespace LayeredCircuit

variable {n m N : ℕ}

/-- The underlying `Cslib.Quantum.Circuit` obtained by flattening the layers. -/
@[expose] def toCircuit (C : LayeredCircuit n) : Quantum.Circuit n :=
  C.layers.flatten

/-- The depth of a layered quantum circuit: the number of disjoint gate layers. -/
@[expose] def depth (C : LayeredCircuit n) : ℕ :=
  C.layers.length

/-- The total number of gates in a layered quantum circuit. -/
@[expose] def gateCount (C : LayeredCircuit n) : ℕ :=
  C.toCircuit.length

/-- The size of a layered quantum circuit: total number of gates plus total number of qubits
(arXiv:2601.03243, §2). -/
@[expose] def size (C : LayeredCircuit n) : ℕ :=
  C.gateCount + n

theorem depth_eq_layers_length (C : LayeredCircuit n) :
    C.depth = C.layers.length :=
  rfl

theorem gateCount_eq_sum_lengths (C : LayeredCircuit n) :
    C.gateCount = (C.layers.map List.length).sum := by
  rw [gateCount, toCircuit, List.length_flatten]

theorem size_eq_gateCount_add (C : LayeredCircuit n) :
    C.size = C.gateCount + n :=
  rfl

/-- Every gate of `C` lies in the gate set `B`. -/
def IsOver (B : Set (Σ k, Gate k)) (C : LayeredCircuit n) : Prop :=
  Quantum.Circuit.IsOver B C.toCircuit

theorem isOver_iff {B : Set (Σ k, Gate k)} {C : LayeredCircuit n} :
    C.IsOver B ↔ Quantum.Circuit.IsOver B C.toCircuit :=
  Iff.rfl

theorem isOver_mono {B₁ B₂ : Set (Σ k, Gate k)} (h : B₁ ⊆ B₂) {C : LayeredCircuit n}
    (hC : C.IsOver B₁) : C.IsOver B₂ :=
  fun g hg => h (hC g hg)

/-- The unitary matrix implemented by `C`. -/
noncomputable def matrix (C : LayeredCircuit n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  Quantum.Circuit.matrix C.toCircuit

/-- The linear isometric action of `C` on `Qubits n`. -/
@[expose] noncomputable def eval (C : LayeredCircuit n) : Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  Quantum.Circuit.eval C.toCircuit

theorem eval_eq_circuit_eval (C : LayeredCircuit n) (ψ : Qubits n) :
    C.eval ψ = Quantum.Circuit.eval C.layers.flatten ψ :=
  rfl

/-- The final state of `C` on computational basis input `|x⟩`. -/
noncomputable def run (C : LayeredCircuit n) (x : Fin n → Bool) : Qubits n :=
  Quantum.Circuit.run C.toCircuit x

theorem eval_eq_unitaryEquiv (C : LayeredCircuit n) (ψ : Qubits n) :
    C.eval ψ = unitaryEquiv C.matrix ψ := by
  simp [eval, matrix, Quantum.Circuit.eval]

theorem run_eq_eval_ket (C : LayeredCircuit n) (x : Fin n → Bool) :
    C.run x = C.eval (ket x) := by
  simp [run, eval, Quantum.Circuit.run]

theorem norm_run (C : LayeredCircuit n) (x : Fin n → Bool) : ‖C.run x‖ = 1 :=
  Quantum.Circuit.norm_run C.toCircuit x

/-- The empty layered circuit of depth `0`. -/
def empty (n : ℕ) : LayeredCircuit n where
  layers := []
  disjoint := by simp

@[simp] theorem toCircuit_empty : (empty n).toCircuit = [] := by simp [toCircuit, empty]
@[simp] theorem depth_empty : (empty n).depth = 0 := by simp [depth, empty]
@[simp] theorem gateCount_empty : (empty n).gateCount = 0 := by simp [gateCount]
@[simp] theorem size_empty : (empty n).size = n := by simp [size]
@[simp] theorem matrix_empty : (empty n).matrix = 1 := by simp [matrix]
@[simp] theorem eval_empty (ψ : Qubits n) : (empty n).eval ψ = ψ := by simp [eval]

theorem isOver_empty (B : Set (Σ k, Gate k)) : (empty n).IsOver B := by
  intro g hg; simp [toCircuit, empty] at hg

/-- A single-layer circuit from a list of pairwise disjoint placed gates. -/
def ofLayer (L : List (PlacedGate n)) (hL : L.Pairwise PlacedGateDisjoint) :
    LayeredCircuit n where
  layers := [L]
  disjoint := by simpa using hL

@[simp] theorem toCircuit_ofLayer (L : List (PlacedGate n))
    (hL : L.Pairwise PlacedGateDisjoint) : (ofLayer L hL).toCircuit = L := by
  simp [toCircuit, ofLayer]

@[simp] theorem depth_ofLayer (L : List (PlacedGate n))
    (hL : L.Pairwise PlacedGateDisjoint) : (ofLayer L hL).depth = 1 := by
  simp [depth, ofLayer]

@[simp] theorem gateCount_ofLayer (L : List (PlacedGate n))
    (hL : L.Pairwise PlacedGateDisjoint) : (ofLayer L hL).gateCount = L.length := by
  simp [gateCount]

@[simp] theorem eval_ofLayer (L : List (PlacedGate n))
    (hL : L.Pairwise PlacedGateDisjoint) (ψ : Qubits n) :
    (ofLayer L hL).eval ψ = Quantum.Circuit.eval L ψ := by
  simp [eval]

theorem isOver_ofLayer {B : Set (Σ k, Gate k)} (L : List (PlacedGate n))
    (hL : L.Pairwise PlacedGateDisjoint) (hB : ∀ g ∈ L, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B) :
    (ofLayer L hL).IsOver B := by
  intro g hg
  rw [toCircuit_ofLayer] at hg
  exact hB g hg

/-- A depth-1 circuit consisting of a single placed gate. -/
def ofGate (g : PlacedGate n) : LayeredCircuit n :=
  ofLayer [g] (List.pairwise_singleton _ _)

@[simp] theorem toCircuit_ofGate (g : PlacedGate n) : (ofGate g).toCircuit = [g] := by
  simp [ofGate]

@[simp] theorem depth_ofGate (g : PlacedGate n) : (ofGate g).depth = 1 := by
  simp [ofGate]

@[simp] theorem gateCount_ofGate (g : PlacedGate n) : (ofGate g).gateCount = 1 := by
  simp [gateCount]

@[simp] theorem eval_ofGate (g : PlacedGate n) (ψ : Qubits n) :
    (ofGate g).eval ψ = g.eval ψ := by
  simp [eval]

theorem isOver_ofGate {B : Set (Σ k, Gate k)} {g : PlacedGate n}
    (hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B) : (ofGate g).IsOver B := by
  intro g' hg'
  simp only [toCircuit_ofGate, List.mem_singleton] at hg'
  subst hg'
  exact hg

/-- Sequential composition of layered circuits: `C` runs first, then `D`. -/
def comp (C D : LayeredCircuit n) : LayeredCircuit n where
  layers := C.layers ++ D.layers
  disjoint := fun L hL => by
    rcases List.mem_append.mp hL with h | h
    · exact C.disjoint L h
    · exact D.disjoint L h

@[simp] theorem toCircuit_comp (C D : LayeredCircuit n) :
    (C.comp D).toCircuit = C.toCircuit ++ D.toCircuit := by
  simp [toCircuit, comp]

@[simp] theorem depth_comp (C D : LayeredCircuit n) :
    (C.comp D).depth = C.depth + D.depth := by
  simp [depth, comp]

@[simp] theorem gateCount_comp (C D : LayeredCircuit n) :
    (C.comp D).gateCount = C.gateCount + D.gateCount := by
  simp [gateCount]

theorem size_comp_le (C D : LayeredCircuit n) :
    (C.comp D).size ≤ C.size + D.size := by
  simp only [size, gateCount_comp]; omega

@[simp] theorem matrix_comp (C D : LayeredCircuit n) :
    (C.comp D).matrix = D.matrix * C.matrix := by
  simp [matrix]

@[simp] theorem eval_comp (C D : LayeredCircuit n) (ψ : Qubits n) :
    (C.comp D).eval ψ = D.eval (C.eval ψ) := by
  simp [eval, Quantum.Circuit.eval_append]

theorem isOver_comp {B : Set (Σ k, Gate k)} {C D : LayeredCircuit n}
    (hC : C.IsOver B) (hD : D.IsOver B) : (C.comp D).IsOver B := by
  intro g hg
  rw [toCircuit_comp, List.mem_append] at hg
  exact hg.elim (hC g) (hD g)

/-- Sequential composition of a list of layered circuits on the same `n` qubits. -/
def concat (Cs : List (LayeredCircuit n)) : LayeredCircuit n :=
  Cs.foldr comp (empty n)

@[simp] theorem concat_nil : concat ([] : List (LayeredCircuit n)) = empty n := by
  simp [concat]

@[simp] theorem concat_cons (C : LayeredCircuit n) (Cs : List (LayeredCircuit n)) :
    concat (C :: Cs) = C.comp (concat Cs) := by
  simp [concat]

theorem depth_concat (Cs : List (LayeredCircuit n)) :
    (concat Cs).depth = (Cs.map depth).sum := by
  induction Cs with
  | nil => simp
  | cons C Cs ih => simp [ih]

theorem gateCount_concat (Cs : List (LayeredCircuit n)) :
    (concat Cs).gateCount = (Cs.map gateCount).sum := by
  induction Cs with
  | nil => simp
  | cons C Cs ih => simp [ih]

theorem isOver_concat {B : Set (Σ k, Gate k)} {Cs : List (LayeredCircuit n)}
    (h : ∀ C ∈ Cs, C.IsOver B) : (concat Cs).IsOver B := by
  induction Cs with
  | nil => exact isOver_empty B
  | cons C Cs ih =>
    exact isOver_comp (h C List.mem_cons_self)
      (ih fun D hD => h D (List.mem_cons_of_mem _ hD))

theorem eval_concat_append (A B : List (LayeredCircuit n)) (ψ : Qubits n) :
    (concat (A ++ B)).eval ψ = (concat B).eval ((concat A).eval ψ) := by
  induction A generalizing ψ with
  | nil => simp
  | cons C Cs ih => simp [ih]

/-- Invert a single placed gate. -/
noncomputable def invPlacedGate (g : PlacedGate n) : PlacedGate n :=
  ⟨g.arity, g.gate⁻¹, g.wires⟩

theorem matrix_invPlacedGate (g : PlacedGate n) :
    (invPlacedGate g).matrix = g.matrix⁻¹ := by
  rw [invPlacedGate, PlacedGate.matrix, PlacedGate.matrix, map_inv]

/-- The adjoint (dagger) of a layered circuit, preserving depth and gate count. -/
noncomputable def dagger (C : LayeredCircuit n) : LayeredCircuit n where
  layers := (C.layers.map fun L => L.reverse.map invPlacedGate).reverse
  disjoint := by
    intro L hL
    rw [List.mem_reverse, List.mem_map] at hL
    obtain ⟨L₀, hL₀, rfl⟩ := hL
    have hrev : L₀.reverse.Pairwise PlacedGateDisjoint :=
      List.pairwise_reverse.mpr ((C.disjoint L₀ hL₀).imp fun h => h.symm)
    exact hrev.map _ fun _ _ h => h

@[simp] theorem depth_dagger (C : LayeredCircuit n) : C.dagger.depth = C.depth := by
  simp [depth, dagger]

@[simp] theorem gateCount_dagger (C : LayeredCircuit n) : C.dagger.gateCount = C.gateCount := by
  simp only [gateCount, toCircuit, dagger, List.length_flatten, List.map_reverse, List.sum_reverse,
    List.map_map]
  congr 1
  exact List.map_congr_left fun L _ => by simp

@[simp] theorem size_dagger (C : LayeredCircuit n) : C.dagger.size = C.size := by
  simp [size]

private theorem matrix_reverse_map_inv (L : List (PlacedGate n)) :
    Quantum.Circuit.matrix (L.reverse.map invPlacedGate) = (Quantum.Circuit.matrix L)⁻¹ := by
  induction L with
  | nil => simp
  | cons g L ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      Quantum.Circuit.matrix_append, Quantum.Circuit.matrix_cons, Quantum.Circuit.matrix_nil,
      one_mul, ih, matrix_invPlacedGate, mul_inv_rev]

@[simp] theorem matrix_dagger (C : LayeredCircuit n) : C.dagger.matrix = C.matrix⁻¹ := by
  simp only [matrix, toCircuit, dagger]
  generalize C.layers = Ls
  induction Ls with
  | nil => simp
  | cons L Ls ih =>
    simp only [List.map_cons, List.reverse_cons, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, Quantum.Circuit.matrix_append, ih,
      matrix_reverse_map_inv, mul_inv_rev]

@[simp] theorem eval_dagger_eval (C : LayeredCircuit n) (ψ : Qubits n) :
    C.dagger.eval (C.eval ψ) = ψ := by
  rw [eval_eq_unitaryEquiv, eval_eq_unitaryEquiv, ← unitaryEquiv_mul, matrix_dagger,
    inv_mul_cancel, unitaryEquiv_one]

@[simp] theorem eval_eval_dagger (C : LayeredCircuit n) (ψ : Qubits n) :
    C.eval (C.dagger.eval ψ) = ψ := by
  rw [eval_eq_unitaryEquiv, eval_eq_unitaryEquiv, ← unitaryEquiv_mul, matrix_dagger,
    mul_inv_cancel, unitaryEquiv_one]

/-- A gate set is closed under inverses. -/
def GateSetInvClosed (B : Set (Σ k, Gate k)) : Prop :=
  ∀ {k} {U : Gate k}, (⟨k, U⟩ : Σ k, Gate k) ∈ B → (⟨k, U⁻¹⟩ : Σ k, Gate k) ∈ B

theorem gateSetInvClosed_iff {B : Set (Σ k, Gate k)} :
    GateSetInvClosed B ↔
      ∀ {k} {U : Gate k}, (⟨k, U⟩ : Σ k, Gate k) ∈ B → (⟨k, U⁻¹⟩ : Σ k, Gate k) ∈ B :=
  Iff.rfl

theorem isOver_dagger {B : Set (Σ k, Gate k)} (hB : GateSetInvClosed B)
    {C : LayeredCircuit n} (hC : C.IsOver B) : C.dagger.IsOver B := by
  intro g hg
  obtain ⟨L', hL', hgL'⟩ := List.mem_flatten.mp hg
  rw [dagger, List.mem_reverse, List.mem_map] at hL'
  obtain ⟨L, hL, rfl⟩ := hL'
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hgL'
  have hg₀' : g₀ ∈ C.toCircuit :=
    List.mem_flatten.mpr ⟨L, hL, List.mem_reverse.mp hg₀⟩
  exact hB (hC g₀ hg₀')

/-- Repeat a layered circuit `k` times sequentially. -/
def iterate (C : LayeredCircuit n) : ℕ → LayeredCircuit n
  | 0 => empty n
  | k + 1 => (iterate C k).comp C

@[simp] theorem depth_iterate (C : LayeredCircuit n) (k : ℕ) :
    (C.iterate k).depth = k * C.depth := by
  induction k with
  | zero => simp [iterate]
  | succ k ih => simp [iterate, ih, Nat.succ_mul]

@[simp] theorem gateCount_iterate (C : LayeredCircuit n) (k : ℕ) :
    (C.iterate k).gateCount = k * C.gateCount := by
  induction k with
  | zero => simp [iterate]
  | succ k ih => simp [iterate, ih, Nat.succ_mul]

@[simp] theorem eval_iterate (C : LayeredCircuit n) (k : ℕ) (ψ : Qubits n) :
    (C.iterate k).eval ψ = (C.eval)^[k] ψ := by
  induction k generalizing ψ with
  | zero => simp [iterate]
  | succ k ih =>
    simp only [iterate, eval_comp, ih, Function.iterate_succ_apply']

theorem isOver_iterate {B : Set (Σ k, Gate k)} {C : LayeredCircuit n}
    (hC : C.IsOver B) (k : ℕ) : (C.iterate k).IsOver B := by
  induction k with
  | zero => exact isOver_empty B
  | succ k ih => exact isOver_comp ih hC

/-- Embed a layered circuit on `m` qubits into an `N`-qubit register along `e : Fin m ↪ Fin N`. -/
def mapWires (e : Fin m ↪ Fin N) (C : LayeredCircuit m) : LayeredCircuit N where
  layers := C.layers.map fun L => L.map (PlacedGate.mapWires e)
  disjoint := by
    intro L hL
    obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
    exact (C.disjoint L₀ hL₀).map _ fun g₁ g₂ h i j hij =>
      h i j (e.injective hij)

@[simp] theorem depth_mapWires (e : Fin m ↪ Fin N) (C : LayeredCircuit m) :
    (C.mapWires e).depth = C.depth := by
  simp [depth, mapWires]

@[simp] theorem gateCount_mapWires (e : Fin m ↪ Fin N) (C : LayeredCircuit m) :
    (C.mapWires e).gateCount = C.gateCount := by
  simp only [gateCount, toCircuit, mapWires, List.length_flatten, List.map_map]
  congr 1
  exact List.map_congr_left fun L _ => by simp

theorem toCircuit_mapWires (e : Fin m ↪ Fin N) (C : LayeredCircuit m) :
    (C.mapWires e).toCircuit = Quantum.Circuit.mapWires e C.toCircuit := by
  simp only [toCircuit, mapWires, Quantum.Circuit.mapWires]
  generalize C.layers = Ls
  induction Ls with
  | nil => rfl
  | cons L Ls ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

theorem eval_mapWires_embedState (e : Fin m ↪ Fin N) (C : LayeredCircuit m)
    (x : Fin N → Bool) (ψ : Qubits m) :
    (C.mapWires e).eval (embedState e x ψ) = embedState e x (C.eval ψ) := by
  rw [eval, eval, toCircuit_mapWires, Quantum.Circuit.eval_mapWires_embedState]

theorem dagger_mapWires (e : Fin m ↪ Fin N) (C : LayeredCircuit m) :
    (C.mapWires e).dagger = C.dagger.mapWires e := by
  apply LayeredCircuit.ext
  simp only [dagger, mapWires, List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun L _ => ?_
  simp only [Function.comp_apply, List.map_reverse, List.map_map]
  rfl

theorem isOver_mapWires {B : Set (Σ k, Gate k)} (e : Fin m ↪ Fin N) {C : LayeredCircuit m}
    (hC : C.IsOver B) : (C.mapWires e).IsOver B := by
  intro g hg
  rw [toCircuit_mapWires, Quantum.Circuit.mapWires, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  exact hC g₀ hg₀

/-- Every gate in `C.mapWires e` only touches wires in the range of `e`. -/
theorem mem_range_of_mem_mapWires {e : Fin m ↪ Fin N} {C : LayeredCircuit m}
    {g : PlacedGate N} (hg : g ∈ (C.mapWires e).toCircuit) (i : Fin g.arity) :
    ∃ j : Fin m, e j = g.wires i := by
  rw [toCircuit_mapWires, Quantum.Circuit.mapWires, List.mem_map] at hg
  obtain ⟨g₀, _, rfl⟩ := hg
  exact ⟨g₀.wires i, rfl⟩

/-! ### Parallel Composition of Disjoint Layered Circuits -/

/-- Zip two layer lists by concatenating corresponding layers. -/
private def zipLayers :
    List (List (PlacedGate N)) → List (List (PlacedGate N)) → List (List (PlacedGate N))
  | [], Ls₂ => Ls₂
  | L₁ :: Ls₁, [] => L₁ :: Ls₁
  | L₁ :: Ls₁, L₂ :: Ls₂ => (L₁ ++ L₂) :: zipLayers Ls₁ Ls₂

private theorem length_zipLayers (Ls₁ Ls₂ : List (List (PlacedGate N))) :
    (zipLayers Ls₁ Ls₂).length = max Ls₁.length Ls₂.length := by
  induction Ls₁ generalizing Ls₂ with
  | nil => simp [zipLayers]
  | cons L₁ Ls₁ ih =>
    cases Ls₂ with
    | nil => simp [zipLayers]
    | cons L₂ Ls₂ =>
      simp only [zipLayers, List.length_cons, ih]
      omega

private theorem flatten_zipLayers_length (Ls₁ Ls₂ : List (List (PlacedGate N))) :
    (zipLayers Ls₁ Ls₂).flatten.length = Ls₁.flatten.length + Ls₂.flatten.length := by
  induction Ls₁ generalizing Ls₂ with
  | nil => simp [zipLayers]
  | cons L₁ Ls₁ ih =>
    cases Ls₂ with
    | nil => simp [zipLayers]
    | cons L₂ Ls₂ =>
      simp only [zipLayers, List.flatten_cons, List.length_append, ih]
      omega

private theorem mem_flatten_zipLayers (Ls₁ Ls₂ : List (List (PlacedGate N)))
    (g : PlacedGate N) :
    g ∈ (zipLayers Ls₁ Ls₂).flatten ↔ g ∈ Ls₁.flatten ∨ g ∈ Ls₂.flatten := by
  induction Ls₁ generalizing Ls₂ with
  | nil => simp [zipLayers]
  | cons L₁ Ls₁ ih =>
    cases Ls₂ with
    | nil => simp [zipLayers]
    | cons L₂ Ls₂ =>
      simp only [zipLayers, List.flatten_cons, List.mem_append, ih]
      tauto

private theorem pairwise_zipLayers {Ls₁ Ls₂ : List (List (PlacedGate N))}
    (h₁ : ∀ L ∈ Ls₁, L.Pairwise PlacedGateDisjoint)
    (h₂ : ∀ L ∈ Ls₂, L.Pairwise PlacedGateDisjoint)
    (hdisj : ∀ g₁ ∈ Ls₁.flatten, ∀ g₂ ∈ Ls₂.flatten, PlacedGateDisjoint g₁ g₂) :
    ∀ L ∈ zipLayers Ls₁ Ls₂, L.Pairwise PlacedGateDisjoint := by
  induction Ls₁ generalizing Ls₂ with
  | nil => simpa [zipLayers] using h₂
  | cons L₁ Ls₁ ih =>
    cases Ls₂ with
    | nil => simpa [zipLayers] using h₁
    | cons L₂ Ls₂ =>
      intro L hL
      simp only [zipLayers, List.mem_cons] at hL
      rcases hL with rfl | hL
      · exact List.pairwise_append.mpr
          ⟨h₁ L₁ List.mem_cons_self, h₂ L₂ List.mem_cons_self,
            fun g₁ hg₁ g₂ hg₂ => hdisj g₁ (by simp [hg₁]) g₂ (by simp [hg₂])⟩
      · exact ih (fun L h => h₁ L (List.mem_cons_of_mem _ h))
          (fun L h => h₂ L (List.mem_cons_of_mem _ h))
          (fun g₁ h1 g₂ h2 => hdisj g₁ (by simp [h1]) g₂ (by simp [h2])) L hL

private theorem matrix_flatten_zipLayers_of_disjoint
    (Ls₁ Ls₂ : List (List (PlacedGate N)))
    (hdisj : ∀ g₁ ∈ Ls₁.flatten, ∀ g₂ ∈ Ls₂.flatten, PlacedGateDisjoint g₁ g₂) :
    Quantum.Circuit.matrix (zipLayers Ls₁ Ls₂).flatten =
      Quantum.Circuit.matrix Ls₂.flatten * Quantum.Circuit.matrix Ls₁.flatten := by
  induction Ls₁ generalizing Ls₂ with
  | nil => simp [zipLayers]
  | cons L₁ Ls₁ ih =>
    cases Ls₂ with
    | nil => simp [zipLayers]
    | cons L₂ Ls₂ =>
      simp only [zipLayers, List.flatten_cons, Quantum.Circuit.matrix_append]
      have hsub : ∀ g₁ ∈ Ls₁.flatten, ∀ g₂ ∈ Ls₂.flatten, PlacedGateDisjoint g₁ g₂ :=
        fun g₁ h1 g₂ h2 => hdisj g₁ (by simp [h1]) g₂ (by simp [h2])
      have hcomm : Quantum.Circuit.matrix L₂ * Quantum.Circuit.matrix Ls₁.flatten =
          Quantum.Circuit.matrix Ls₁.flatten * Quantum.Circuit.matrix L₂ :=
        circuit_matrix_mul_comm_of_disjoint fun g₂ h2 g₁ h1 =>
          (hdisj g₁ (by simp [h1]) g₂ (by simp [h2])).symm
      rw [ih Ls₂ hsub]
      calc (Quantum.Circuit.matrix Ls₂.flatten * Quantum.Circuit.matrix Ls₁.flatten) *
            (Quantum.Circuit.matrix L₂ * Quantum.Circuit.matrix L₁)
          = Quantum.Circuit.matrix Ls₂.flatten *
              (Quantum.Circuit.matrix Ls₁.flatten * Quantum.Circuit.matrix L₂) *
              Quantum.Circuit.matrix L₁ := by simp only [mul_assoc]
        _ = Quantum.Circuit.matrix Ls₂.flatten *
              (Quantum.Circuit.matrix L₂ * Quantum.Circuit.matrix Ls₁.flatten) *
              Quantum.Circuit.matrix L₁ := by rw [← hcomm]
        _ = (Quantum.Circuit.matrix Ls₂.flatten * Quantum.Circuit.matrix L₂) *
              (Quantum.Circuit.matrix Ls₁.flatten * Quantum.Circuit.matrix L₁) := by
          simp only [mul_assoc]

/-- Parallel composition of two layered circuits on disjoint wires. -/
def parTwo (C₁ C₂ : LayeredCircuit N)
    (hdisj : ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) :
    LayeredCircuit N where
  layers := zipLayers C₁.layers C₂.layers
  disjoint := pairwise_zipLayers C₁.disjoint C₂.disjoint hdisj

@[simp] theorem depth_parTwo (C₁ C₂ : LayeredCircuit N)
    (hdisj : ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) :
    (parTwo C₁ C₂ hdisj).depth = max C₁.depth C₂.depth :=
  length_zipLayers C₁.layers C₂.layers

@[simp] theorem gateCount_parTwo (C₁ C₂ : LayeredCircuit N)
    (hdisj : ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) :
    (parTwo C₁ C₂ hdisj).gateCount = C₁.gateCount + C₂.gateCount :=
  flatten_zipLayers_length C₁.layers C₂.layers

theorem mem_toCircuit_parTwo (C₁ C₂ : LayeredCircuit N)
    (hdisj : ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂)
    (g : PlacedGate N) :
    g ∈ (parTwo C₁ C₂ hdisj).toCircuit ↔ g ∈ C₁.toCircuit ∨ g ∈ C₂.toCircuit :=
  mem_flatten_zipLayers C₁.layers C₂.layers g

theorem matrix_parTwo (C₁ C₂ : LayeredCircuit N)
    (hdisj : ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) :
    (parTwo C₁ C₂ hdisj).matrix = C₂.matrix * C₁.matrix :=
  matrix_flatten_zipLayers_of_disjoint C₁.layers C₂.layers hdisj

theorem eval_parTwo (C₁ C₂ : LayeredCircuit N)
    (hdisj : ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂)
    (ψ : Qubits N) :
    (parTwo C₁ C₂ hdisj).eval ψ = C₂.eval (C₁.eval ψ) := by
  rw [eval_eq_unitaryEquiv, matrix_parTwo, unitaryEquiv_mul]
  rfl

theorem isOver_parTwo {B : Set (Σ k, Gate k)} {C₁ C₂ : LayeredCircuit N}
    (hdisj : ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂)
    (h₁ : C₁.IsOver B) (h₂ : C₂.IsOver B) : (parTwo C₁ C₂ hdisj).IsOver B := by
  intro g hg
  rcases (mem_toCircuit_parTwo C₁ C₂ hdisj g).mp hg with h | h
  · exact h₁ g h
  · exact h₂ g h

/-- Fold `zipLayers` across a list of layered circuits. -/
private def parallelLayers (Cs : List (LayeredCircuit N)) : List (List (PlacedGate N)) :=
  Cs.foldr (fun C acc => zipLayers C.layers acc) []

private theorem mem_flatten_parallelLayers (Cs : List (LayeredCircuit N)) (g : PlacedGate N) :
    g ∈ (parallelLayers Cs).flatten ↔ ∃ C ∈ Cs, g ∈ C.toCircuit := by
  induction Cs with
  | nil => simp [parallelLayers]
  | cons C Cs ih =>
    change g ∈ (zipLayers C.layers (parallelLayers Cs)).flatten ↔ _
    rw [mem_flatten_zipLayers, ih]
    constructor
    · rintro (h | ⟨D, hD, hg⟩)
      · exact ⟨C, List.mem_cons_self, h⟩
      · exact ⟨D, List.mem_cons_of_mem _ hD, hg⟩
    · rintro ⟨D, hD, hg⟩
      rcases List.mem_cons.mp hD with rfl | hD
      · exact Or.inl hg
      · exact Or.inr ⟨D, hD, hg⟩

private theorem length_parallelLayers_le (Cs : List (LayeredCircuit N)) {d : ℕ}
    (hd : ∀ C ∈ Cs, C.depth ≤ d) : (parallelLayers Cs).length ≤ d := by
  induction Cs with
  | nil => simp [parallelLayers]
  | cons C Cs ih =>
    change (zipLayers C.layers (parallelLayers Cs)).length ≤ d
    rw [length_zipLayers]
    exact max_le (hd C List.mem_cons_self)
      (ih fun D hD => hd D (List.mem_cons_of_mem _ hD))

private theorem flatten_length_parallelLayers (Cs : List (LayeredCircuit N)) :
    (parallelLayers Cs).flatten.length = (Cs.map gateCount).sum := by
  induction Cs with
  | nil => simp [parallelLayers]
  | cons C Cs ih =>
    change (zipLayers C.layers (parallelLayers Cs)).flatten.length = _
    rw [flatten_zipLayers_length, ih]
    rfl

private theorem pairwise_parallelLayers (Cs : List (LayeredCircuit N))
    (hdisj : Cs.Pairwise fun C₁ C₂ =>
      ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) :
    ∀ L ∈ parallelLayers Cs, L.Pairwise PlacedGateDisjoint := by
  induction Cs with
  | nil => simp [parallelLayers]
  | cons C Cs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hdisj
    refine pairwise_zipLayers C.disjoint (ih htail) fun g₁ hg₁ g₂ hg₂ => ?_
    obtain ⟨D, hD, hgD⟩ := (mem_flatten_parallelLayers Cs g₂).mp hg₂
    exact hhead D hD g₁ hg₁ g₂ hgD

private theorem matrix_flatten_parallelLayers (Cs : List (LayeredCircuit N))
    (hdisj : Cs.Pairwise fun C₁ C₂ =>
      ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) :
    Quantum.Circuit.matrix (parallelLayers Cs).flatten = (concat Cs).matrix := by
  induction Cs with
  | nil => simp [parallelLayers]
  | cons C Cs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hdisj
    change Quantum.Circuit.matrix (zipLayers C.layers (parallelLayers Cs)).flatten = _
    rw [matrix_flatten_zipLayers_of_disjoint, ih htail, concat_cons, matrix_comp]
    · rfl
    · intro g₁ hg₁ g₂ hg₂
      obtain ⟨D, hD, hgD⟩ := (mem_flatten_parallelLayers Cs g₂).mp hg₂
      exact hhead D hD g₁ hg₁ g₂ hgD

/-- Parallel composition of a list of pairwise disjoint layered circuits on `N` qubits. -/
def parallel (Cs : List (LayeredCircuit N))
    (hdisj : Cs.Pairwise fun C₁ C₂ =>
      ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) :
    LayeredCircuit N where
  layers := parallelLayers Cs
  disjoint := pairwise_parallelLayers Cs hdisj

theorem mem_toCircuit_parallel (Cs : List (LayeredCircuit N))
    (hdisj : Cs.Pairwise fun C₁ C₂ =>
      ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂)
    (g : PlacedGate N) :
    g ∈ (parallel Cs hdisj).toCircuit ↔ ∃ C ∈ Cs, g ∈ C.toCircuit :=
  mem_flatten_parallelLayers Cs g

theorem depth_parallel_le (Cs : List (LayeredCircuit N))
    (hdisj : Cs.Pairwise fun C₁ C₂ =>
      ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂)
    {d : ℕ} (hd : ∀ C ∈ Cs, C.depth ≤ d) :
    (parallel Cs hdisj).depth ≤ d :=
  length_parallelLayers_le Cs hd

theorem gateCount_parallel (Cs : List (LayeredCircuit N))
    (hdisj : Cs.Pairwise fun C₁ C₂ =>
      ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) :
    (parallel Cs hdisj).gateCount = (Cs.map gateCount).sum :=
  flatten_length_parallelLayers Cs

theorem matrix_parallel (Cs : List (LayeredCircuit N))
    (hdisj : Cs.Pairwise fun C₁ C₂ =>
      ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) :
    (parallel Cs hdisj).matrix = (concat Cs).matrix :=
  matrix_flatten_parallelLayers Cs hdisj

theorem eval_parallel (Cs : List (LayeredCircuit N))
    (hdisj : Cs.Pairwise fun C₁ C₂ =>
      ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂)
    (ψ : Qubits N) :
    (parallel Cs hdisj).eval ψ = (concat Cs).eval ψ := by
  rw [eval_eq_unitaryEquiv, matrix_parallel, ← eval_eq_unitaryEquiv]

theorem isOver_parallel {B : Set (Σ k, Gate k)} (Cs : List (LayeredCircuit N))
    (hdisj : Cs.Pairwise fun C₁ C₂ =>
      ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂)
    (hB : ∀ C ∈ Cs, C.IsOver B) :
    (parallel Cs hdisj).IsOver B := by
  intro g hg
  obtain ⟨C, hC, hgC⟩ := (mem_toCircuit_parallel Cs hdisj g).mp hg
  exact hB C hC g hgC

/-- Helper: embeddings with disjoint ranges produce disjoint mapped circuits. -/
theorem disjoint_mapWires_of_disjoint {m₁ m₂ : ℕ}
    {e₁ : Fin m₁ ↪ Fin N} {e₂ : Fin m₂ ↪ Fin N}
    (he : ∀ i j, e₁ i ≠ e₂ j) (C₁ : LayeredCircuit m₁) (C₂ : LayeredCircuit m₂) :
    ∀ g₁ ∈ (C₁.mapWires e₁).toCircuit, ∀ g₂ ∈ (C₂.mapWires e₂).toCircuit,
      PlacedGateDisjoint g₁ g₂ := by
  intro g₁ hg₁ g₂ hg₂ i j
  obtain ⟨i', hi'⟩ := mem_range_of_mem_mapWires hg₁ i
  obtain ⟨j', hj'⟩ := mem_range_of_mem_mapWires hg₂ j
  rw [← hi', ← hj']
  exact he i' j'

end LayeredCircuit

end Papers.arxiv_2601_03243
