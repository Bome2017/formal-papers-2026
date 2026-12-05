module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhong Nie, Wei Zi, "Nearly optimal
   quantum circuits for Boolean oracles", arXiv:2607.28402, https://arxiv.org/abs/2607.28402.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Quantum Boolean Oracles (`arXiv:2607.28402`)

This module defines the quantum circuit model, ASAP circuit depth, clean-ancilla implementation,
Boolean / partial Boolean / sparse Boolean quantum oracles, and classical reversible gate
primitives on top of `Cslib.Quantum` (`CslibFrontier.Computability.Circuit.Quantum.Basic`).

## Main definitions

* `Papers.arxiv_2607_28402.nctGateSet`: the constant-size, width-3 gate set
  `{NOT, CNOT, Toffoli}`.
* `Papers.arxiv_2607_28402.wireSet`, `wireDepths`, `circuitDepth`: wire footprints and ASAP
  circuit depth of a `Cslib.Quantum.Circuit N`.
* `Papers.arxiv_2607_28402.embedAncilla`, `ImplementsWithAncilla`: Definition 4 (implementation
  of an `N`-qubit unitary with `m` clean ancilla qubits).
* `Papers.arxiv_2607_28402.ImplementsBooleanOracle`, `ImplementsPartialBooleanOracle`,
  `ImplementsSparseBooleanOracle`: Definitions 1–3 (total, partial, and sparse Boolean oracles).
* `Papers.arxiv_2607_28402.ComputesClassical`: basis-state action of classical reversible
  circuits, with composition, wire-mapping, and reverse/uncomputation lemmas.
* `Papers.arxiv_2607_28402.notGate`, `cnotGate`, `toffoliGate`, `swapCircuit`: placed gate
  constructors in `nctGateSet`.

## Source correspondence (`arXiv:2607.28402`, `main.tex`)

* Definition (Boolean oracle), `main.tex:146-150`.
* Definition (Partial Boolean oracle), `main.tex:152-156`.
* Definition (Sparse Boolean oracle), `main.tex:158-162`.
* Definition (Implementation with `m` ancilla), `main.tex:165-169`.
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset Matrix

/-! ### Standard `{NOT, CNOT, Toffoli}` gate set -/

/-- The 3-gate constant-width reversible gate set `{NOT, CNOT, Toffoli}` of arity at most `3`. -/
noncomputable def nctGateSet : Set (Σ k, Gate k) :=
  {⟨1, Gate.not⟩, ⟨2, Gate.cnot⟩, ⟨3, Gate.toffoli⟩}

/-- Every gate in `nctGateSet` has arity between `1` and `3`. -/
theorem arity_mem_nctGateSet {g : Σ k, Gate k} (hg : g ∈ nctGateSet) :
    1 ≤ g.1 ∧ g.1 ≤ 3 := by
  rcases hg with rfl | rfl | rfl <;> simp

/-- Every gate in `nctGateSet` is self-inverse (`g * g = 1`). -/
theorem mul_self_of_mem_nctGateSet {g : Σ k, Gate k} (hg : g ∈ nctGateSet) :
    g.2 * g.2 = 1 := by
  have hInvol : ∀ {k : ℕ} (f : (Fin k → Bool) → Fin k → Bool) (hf : Function.Involutive f),
      Gate.ofInvolutive f hf * Gate.ofInvolutive f hf = 1 := by
    intro k f hf
    apply Subtype.ext
    ext y x
    simp only [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply,
      Gate.ofInvolutive, Gate.ofPerm_apply, Function.Involutive.coe_toPerm]
    rw [Finset.sum_eq_single (f x)]
    · by_cases hyx : y = x
      · simp [hyx, hf x]
      · have hne : y ≠ f (f x) := by rwa [hf x]
        simp [hyx, hne]
    · intro z _ hz
      simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  rcases hg with rfl | rfl | rfl
  · exact hInvol _ _
  · exact hInvol _ _
  · exact hInvol _ _

/-- The `NOT` gate belongs to `nctGateSet`. -/
theorem not_mem_nctGateSet : (⟨1, Gate.not⟩ : Σ k, Gate k) ∈ nctGateSet := by
  simp [nctGateSet]

/-- The `CNOT` gate belongs to `nctGateSet`. -/
theorem cnot_mem_nctGateSet : (⟨2, Gate.cnot⟩ : Σ k, Gate k) ∈ nctGateSet := by
  simp [nctGateSet]

/-- The `Toffoli` gate belongs to `nctGateSet`. -/
theorem toffoli_mem_nctGateSet : (⟨3, Gate.toffoli⟩ : Σ k, Gate k) ∈ nctGateSet := by
  simp [nctGateSet]

/-- Appending two circuits preserves `Circuit.IsOver`. -/
theorem isOver_append {N : ℕ} {B : Set (Σ k, Gate k)} {C₁ C₂ : Circuit N}
    (h₁ : Circuit.IsOver B C₁) (h₂ : Circuit.IsOver B C₂) : Circuit.IsOver B (C₁ ++ C₂) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact h₁ g h
  · exact h₂ g h

/-- The empty circuit is over any gate set. -/
theorem isOver_nil {N : ℕ} (B : Set (Σ k, Gate k)) : Circuit.IsOver B ([] : Circuit N) := by
  intro _ h; cases h

/-- Reversing a circuit preserves `Circuit.IsOver`. -/
theorem isOver_reverse {N : ℕ} {B : Set (Σ k, Gate k)} {C : Circuit N}
    (h : Circuit.IsOver B C) : Circuit.IsOver B C.reverse := by
  intro g hg
  exact h g (List.mem_reverse.mp hg)

/-- Wire-remapping a circuit preserves `Circuit.IsOver`. -/
theorem isOver_mapWires {m N : ℕ} {B : Set (Σ k, Gate k)} (e : Fin m ↪ Fin N) {C : Circuit m}
    (h : Circuit.IsOver B C) : Circuit.IsOver B (Circuit.mapWires e C) := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩
  exact h g' hg'

/-- Flattening a list of circuits over `B` stays over `B`. -/
theorem isOver_flatMap {N : ℕ} {α : Type*} {B : Set (Σ k, Gate k)} (l : List α)
    (f : α → Circuit N) (h : ∀ a ∈ l, Circuit.IsOver B (f a)) :
    Circuit.IsOver B (l.flatMap f) := by
  intro g hg
  rcases List.mem_flatMap.mp hg with ⟨a, ha, hga⟩
  exact h a ha g hga

/-- Every gate in a circuit over `nctGateSet` has positive arity. -/
theorem arity_pos_of_isOver_nct {N : ℕ} {C : Circuit N} (h : Circuit.IsOver nctGateSet C) :
    ∀ g ∈ C, 0 < g.arity := fun g hg =>
  Nat.lt_of_lt_of_le Nat.zero_lt_one (arity_mem_nctGateSet (h g hg)).1

/-! ### Wire footprints and ASAP circuit depth -/

/-- The finite set of qubits touched by a placed gate `g`. -/
def wireSet {N : ℕ} (g : PlacedGate N) : Finset (Fin N) :=
  Finset.univ.image g.wires

/-- Membership in `wireSet g` is equivalent to lying in the range of `g.wires`. -/
theorem mem_wireSet {N : ℕ} {g : PlacedGate N} {i : Fin N} :
    i ∈ wireSet g ↔ ∃ j : Fin g.arity, g.wires j = i := by
  simp [wireSet]

/-- The set of all qubits touched by any gate in a circuit `C`. -/
def circuitWires {N : ℕ} (C : Circuit N) : Finset (Fin N) :=
  C.foldl (fun acc g => acc ∪ wireSet g) ∅

/-- Membership in `circuitWires C` means some gate of `C` acts on wire `i`. -/
theorem mem_circuitWires {N : ℕ} {C : Circuit N} {i : Fin N} :
    i ∈ circuitWires C ↔ ∃ g ∈ C, i ∈ wireSet g := by
  suffices ∀ (acc : Finset (Fin N)),
      i ∈ C.foldl (fun s g => s ∪ wireSet g) acc ↔ i ∈ acc ∨ ∃ g ∈ C, i ∈ wireSet g by
    simpa [circuitWires] using this ∅
  induction C with
  | nil => intro acc; simp
  | cons g C ih =>
    intro acc
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    tauto

/-- `wireSet` of a remapped gate is the image of its `wireSet` under `e`. -/
theorem wireSet_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (g : PlacedGate m) :
    wireSet (g.mapWires e) = (wireSet g).map e := by
  ext i
  simp only [mem_wireSet, Finset.mem_map, PlacedGate.mapWires, Function.Embedding.trans_apply]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨g.wires j, ⟨j, rfl⟩, rfl⟩
  · rintro ⟨k, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩

/-- `circuitWires` of a remapped circuit is contained in the image of `e`. -/
theorem circuitWires_mapWires_subset {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m) :
    circuitWires (Circuit.mapWires e C) ⊆ Finset.univ.map e := by
  intro i hi
  rcases mem_circuitWires.mp hi with ⟨g, hg, hig⟩
  rcases List.mem_map.mp hg with ⟨g', _, rfl⟩
  rw [wireSet_mapWires, Finset.mem_map] at hig
  rcases hig with ⟨k, _, rfl⟩
  exact Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩

/-- `circuitWires` of an appended circuit is the union of their wire footprints. -/
theorem circuitWires_append {N : ℕ} (C₁ C₂ : Circuit N) :
    circuitWires (C₁ ++ C₂) = circuitWires C₁ ∪ circuitWires C₂ := by
  ext i
  simp only [mem_circuitWires, Finset.mem_union, List.mem_append]
  constructor
  · rintro ⟨g, h1 | h2, hi⟩
    · exact Or.inl ⟨g, h1, hi⟩
    · exact Or.inr ⟨g, h2, hi⟩
  · rintro (⟨g, h1, hi⟩ | ⟨g, h2, hi⟩)
    · exact ⟨g, Or.inl h1, hi⟩
    · exact ⟨g, Or.inr h2, hi⟩

/-- Updating the ASAP wire-depth map after scheduling one placed gate `g`. -/
def stepWireDepths {N : ℕ} (w : Fin N → ℕ) (g : PlacedGate N) : Fin N → ℕ :=
  let t := (wireSet g).sup w
  fun i => if i ∈ wireSet g then t + 1 else w i

/-- The ASAP wire-depth map of a circuit `C : Circuit N`. -/
def wireDepths {N : ℕ} (C : Circuit N) : Fin N → ℕ :=
  C.foldl stepWireDepths (fun _ => 0)

/-- The depth of a quantum circuit `C : Circuit N`, defined as the maximum ASAP wire depth. -/
def circuitDepth {N : ℕ} (C : Circuit N) : ℕ :=
  Finset.univ.sup (wireDepths C)

/-- Two circuits act on disjoint sets of qubits. -/
def CircuitsDisjoint {N : ℕ} (C₁ C₂ : Circuit N) : Prop :=
  Disjoint (circuitWires C₁) (circuitWires C₂)

/-- `wireDepths` of an appended circuit continues folding from `wireDepths C₁`. -/
theorem wireDepths_append {N : ℕ} (C₁ C₂ : Circuit N) :
    wireDepths (C₁ ++ C₂) = C₂.foldl stepWireDepths (wireDepths C₁) := by
  simp [wireDepths, List.foldl_append]

/-- Every wire depth is at most `circuitDepth C`. -/
theorem wireDepths_le_circuitDepth {N : ℕ} (C : Circuit N) (i : Fin N) :
    wireDepths C i ≤ circuitDepth C :=
  Finset.le_sup (f := wireDepths C) (Finset.mem_univ i)

/-- `stepWireDepths` is monotone in the wire-depth map. -/
theorem stepWireDepths_mono {N : ℕ} {w₁ w₂ : Fin N → ℕ} (h : ∀ i, w₁ i ≤ w₂ i)
    (g : PlacedGate N) (i : Fin N) :
    stepWireDepths w₁ g i ≤ stepWireDepths w₂ g i := by
  dsimp only [stepWireDepths]
  split_ifs
  · exact Nat.add_le_add_right (Finset.sup_mono_fun fun j _ => h j) 1
  · exact h i

/-- `stepWireDepths` never decreases any wire depth. -/
theorem le_stepWireDepths {N : ℕ} (w : Fin N → ℕ) (g : PlacedGate N) (i : Fin N) :
    w i ≤ stepWireDepths w g i := by
  dsimp only [stepWireDepths]
  split_ifs with hi
  · exact Nat.le_succ_of_le (Finset.le_sup (f := w) hi)
  · exact le_rfl

/-- `stepWireDepths` commutes with adding a uniform constant offset. -/
theorem stepWireDepths_add_const {N : ℕ} (w : Fin N → ℕ) (d : ℕ) (g : PlacedGate N) (i : Fin N) :
    stepWireDepths (fun j => w j + d) g i = stepWireDepths w g i + d := by
  dsimp only [stepWireDepths]
  split_ifs with hi
  · have hsup : (wireSet g).sup (fun j => w j + d) = (wireSet g).sup w + d := by
      apply le_antisymm
      · refine Finset.sup_le fun j hj => ?_
        exact Nat.add_le_add_right (Finset.le_sup (f := w) hj) d
      · have hne : (wireSet g).Nonempty := ⟨i, hi⟩
        obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup (wireSet g) hne w
        rw [hmax]
        exact Finset.le_sup (f := fun j => w j + d) hj
    rw [hsup]
    omega
  · rfl

private theorem foldl_stepWireDepths_mono {N : ℕ} (C : Circuit N) {w₁ w₂ : Fin N → ℕ}
    (h : ∀ i, w₁ i ≤ w₂ i) (i : Fin N) :
    C.foldl stepWireDepths w₁ i ≤ C.foldl stepWireDepths w₂ i := by
  induction C generalizing w₁ w₂ with
  | nil => exact h i
  | cons g C ih => exact ih (stepWireDepths_mono h g)

private theorem foldl_stepWireDepths_add_const {N : ℕ} (C : Circuit N) (w : Fin N → ℕ) (d : ℕ)
    (i : Fin N) :
    C.foldl stepWireDepths (fun j => w j + d) i = C.foldl stepWireDepths w i + d := by
  induction C generalizing w with
  | nil => rfl
  | cons g C ih =>
    simp only [List.foldl_cons]
    have hstep : stepWireDepths (fun j => w j + d) g = fun j => stepWireDepths w g j + d :=
      funext (stepWireDepths_add_const w d g)
    rw [hstep, ih]

private theorem foldl_stepWireDepths_of_not_mem {N : ℕ} (C : Circuit N) (w : Fin N → ℕ) {i : Fin N}
    (hi : i ∉ circuitWires C) :
    C.foldl stepWireDepths w i = w i := by
  induction C generalizing w with
  | nil => rfl
  | cons g C ih =>
    have hg : i ∉ wireSet g := fun h => hi (mem_circuitWires.mpr ⟨g, List.mem_cons_self .., h⟩)
    have hC : i ∉ circuitWires C := fun h => by
      rcases mem_circuitWires.mp h with ⟨g', hg', hi'⟩
      exact hi (mem_circuitWires.mpr ⟨g', List.mem_cons_of_mem g hg', hi'⟩)
    simp only [List.foldl_cons, ih _ hC, stepWireDepths, hg, ↓reduceIte]

private theorem foldl_stepWireDepths_congr_on_wires {N : ℕ} (C : Circuit N) {w₁ w₂ : Fin N → ℕ}
    (h : ∀ i ∈ circuitWires C, w₁ i = w₂ i) {i : Fin N} (hi : i ∈ circuitWires C) :
    C.foldl stepWireDepths w₁ i = C.foldl stepWireDepths w₂ i := by
  induction C generalizing w₁ w₂ with
  | nil =>
    exfalso
    rcases mem_circuitWires.mp hi with ⟨_, hg, _⟩
    cases hg
  | cons g C ih =>
    have hEqg : ∀ j ∈ wireSet g, w₁ j = w₂ j := fun j hj =>
      h j (mem_circuitWires.mpr ⟨g, List.mem_cons_self .., hj⟩)
    have hsup : (wireSet g).sup w₁ = (wireSet g).sup w₂ :=
      Finset.sup_congr rfl hEqg
    have hstep : ∀ j ∈ circuitWires (g :: C),
        stepWireDepths w₁ g j = stepWireDepths w₂ g j := by
      intro j hj
      dsimp only [stepWireDepths]
      split_ifs with hjg
      · rw [hsup]
      · exact h j hj
    simp only [List.foldl_cons]
    by_cases hiC : i ∈ circuitWires C
    · exact ih (fun j hj => hstep j (by
        rcases mem_circuitWires.mp hj with ⟨g', hg', hj'⟩
        exact mem_circuitWires.mpr ⟨g', List.mem_cons_of_mem g hg', hj'⟩)) hiC
    · rw [foldl_stepWireDepths_of_not_mem C _ hiC, foldl_stepWireDepths_of_not_mem C _ hiC]
      exact hstep i hi

/-- The empty circuit has depth `0`. -/
@[simp] theorem circuitDepth_nil {N : ℕ} : circuitDepth ([] : Circuit N) = 0 := by
  simp [circuitDepth, wireDepths]

/-- Wires not touched by `C` have wire depth `0`. -/
theorem wireDepths_eq_zero_of_not_mem {N : ℕ} {C : Circuit N} {i : Fin N}
    (hi : i ∉ circuitWires C) : wireDepths C i = 0 :=
  foldl_stepWireDepths_of_not_mem C (fun _ => 0) hi

/-- A single gate of positive arity has circuit depth `1`. -/
theorem circuitDepth_singleton {N : ℕ} (g : PlacedGate N) (hg : 0 < g.arity) :
    circuitDepth [g] = 1 := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    simp only [wireDepths, List.foldl_cons, List.foldl_nil, stepWireDepths]
    split_ifs <;> simp
  · have hmem : g.wires ⟨0, hg⟩ ∈ wireSet g := mem_wireSet.mpr ⟨⟨0, hg⟩, rfl⟩
    have hle : wireDepths [g] (g.wires ⟨0, hg⟩) ≤ circuitDepth [g] :=
      wireDepths_le_circuitDepth [g] (g.wires ⟨0, hg⟩)
    have hval : wireDepths [g] (g.wires ⟨0, hg⟩) = 1 := by
      simp [wireDepths, stepWireDepths, hmem]
    omega

/-- Sequential composition of circuits has depth at most the sum of their depths. -/
theorem circuitDepth_append_le {N : ℕ} (C₁ C₂ : Circuit N) :
    circuitDepth (C₁ ++ C₂) ≤ circuitDepth C₁ + circuitDepth C₂ := by
  refine Finset.sup_le fun i _ => ?_
  have hle : ∀ j, wireDepths C₁ j ≤ (fun _ => 0) j + circuitDepth C₁ := fun j => by
    have := wireDepths_le_circuitDepth C₁ j
    omega
  have h1 : wireDepths (C₁ ++ C₂) i ≤ wireDepths C₂ i + circuitDepth C₁ := by
    rw [wireDepths_append]
    calc C₂.foldl stepWireDepths (wireDepths C₁) i
        ≤ C₂.foldl stepWireDepths (fun j => (0 : ℕ) + circuitDepth C₁) i :=
          foldl_stepWireDepths_mono C₂ hle i
      _ = C₂.foldl stepWireDepths (fun _ => 0) i + circuitDepth C₁ :=
          foldl_stepWireDepths_add_const C₂ (fun _ => 0) (circuitDepth C₁) i
      _ = wireDepths C₂ i + circuitDepth C₁ := rfl
  have h2 : wireDepths C₂ i ≤ circuitDepth C₂ := wireDepths_le_circuitDepth C₂ i
  omega

/-- Parallel composition of circuits on disjoint wire sets has depth equal to the max depth. -/
theorem circuitDepth_append_of_disjoint {N : ℕ} {C₁ C₂ : Circuit N}
    (h : CircuitsDisjoint C₁ C₂) :
    circuitDepth (C₁ ++ C₂) = max (circuitDepth C₁) (circuitDepth C₂) := by
  have hw : ∀ i, wireDepths (C₁ ++ C₂) i =
      if i ∈ circuitWires C₂ then wireDepths C₂ i else wireDepths C₁ i := by
    intro i
    rw [wireDepths_append]
    split_ifs with hi
    · exact foldl_stepWireDepths_congr_on_wires C₂ (fun j hj =>
        wireDepths_eq_zero_of_not_mem (Finset.disjoint_right.mp h hj)) hi
    · exact foldl_stepWireDepths_of_not_mem C₂ (wireDepths C₁) hi
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    rw [hw i]
    split_ifs
    · exact le_max_of_le_right (wireDepths_le_circuitDepth C₂ i)
    · exact le_max_of_le_left (wireDepths_le_circuitDepth C₁ i)
  · refine max_le ?_ ?_
    · refine Finset.sup_le fun i _ => ?_
      by_cases hi : i ∈ circuitWires C₂
      · rw [wireDepths_eq_zero_of_not_mem (Finset.disjoint_right.mp h hi)]
        exact Nat.zero_le _
      · have hle := wireDepths_le_circuitDepth (C₁ ++ C₂) i
        rw [hw i, ite_eq_right hi] at hle
        exact hle
    · refine Finset.sup_le fun i _ => ?_
      by_cases hi : i ∈ circuitWires C₂
      · have hle := wireDepths_le_circuitDepth (C₁ ++ C₂) i
        rw [hw i, ite_eq_left hi] at hle
        exact hle
      · rw [wireDepths_eq_zero_of_not_mem hi]
        exact Nat.zero_le _

/-- Wire-remapping preserves circuit depth. -/
theorem circuitDepth_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m) :
    circuitDepth (Circuit.mapWires e C) = circuitDepth C := by
  have hfold : ∀ (wN : Fin N → ℕ) (wm : Fin m → ℕ),
      (∀ i, wN (e i) = wm i) →
      (∀ j, (∀ i, e i ≠ j) → wN j = 0) →
      (∀ i, (Circuit.mapWires e C).foldl stepWireDepths wN (e i) = C.foldl stepWireDepths wm i) ∧
      (∀ j, (∀ i, e i ≠ j) → (Circuit.mapWires e C).foldl stepWireDepths wN j = 0) := by
    induction C with
    | nil => intro wN wm h1 h2; exact ⟨h1, h2⟩
    | cons g C ih =>
      intro wN wm h1 h2
      simp only [Circuit.mapWires_cons, List.foldl_cons]
      refine ih (stepWireDepths wN (g.mapWires e)) (stepWireDepths wm g) ?_ ?_
      · intro i
        dsimp only [stepWireDepths]
        have hmem : e i ∈ wireSet (g.mapWires e) ↔ i ∈ wireSet g := by
          rw [wireSet_mapWires, Finset.mem_map']
        have hsup : (wireSet (g.mapWires e)).sup wN = (wireSet g).sup wm := by
          rw [wireSet_mapWires, Finset.sup_map]
          exact Finset.sup_congr rfl fun k _ => h1 k
        by_cases hi : i ∈ wireSet g
        · rw [ite_eq_left (hmem.mpr hi), ite_eq_left hi, hsup]
        · rw [ite_eq_right (fun h => hi (hmem.mp h)), ite_eq_right hi, h1 i]
      · intro j hj
        dsimp only [stepWireDepths]
        have hnot : j ∉ wireSet (g.mapWires e) := by
          rw [wireSet_mapWires, Finset.mem_map]
          rintro ⟨k, _, rfl⟩
          exact hj k rfl
        simp [hnot, h2 j hj]
  obtain ⟨h1, h2⟩ := hfold (fun _ => 0) (fun _ => 0) (fun _ => rfl) (fun _ _ => rfl)
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    by_cases hj : ∃ i, e i = j
    · rcases hj with ⟨i, rfl⟩
      rw [show wireDepths (Circuit.mapWires e C) (e i) = wireDepths C i from h1 i]
      exact wireDepths_le_circuitDepth C i
    · push Not at hj
      rw [show wireDepths (Circuit.mapWires e C) j = 0 from h2 j hj]
      exact Nat.zero_le _
  · refine Finset.sup_le fun i _ => ?_
    rw [← show wireDepths (Circuit.mapWires e C) (e i) = wireDepths C i from h1 i]
    exact wireDepths_le_circuitDepth (Circuit.mapWires e C) (e i)

/-- Flattening pairwise wire-disjoint circuits gives depth at most the maximum depth. -/
theorem circuitDepth_flatMap_le_of_pairwise_disjoint {N : ℕ} {α : Type*} (l : List α)
    (f : α → Circuit N) {D : ℕ} (hD : ∀ a ∈ l, circuitDepth (f a) ≤ D)
    (hdisj : l.Pairwise fun a b => CircuitsDisjoint (f a) (f b)) :
    circuitDepth (l.flatMap f) ≤ D := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hdisj
    have hdisj_head : CircuitsDisjoint (f a) (l.flatMap f) := by
      rw [CircuitsDisjoint, Finset.disjoint_left]
      intro i hi₁ hi₂
      rcases mem_circuitWires.mp hi₂ with ⟨g, hg, hig⟩
      rcases List.mem_flatMap.mp hg with ⟨b, hb, hgb⟩
      exact Finset.disjoint_left.mp (ha b hb) hi₁ (mem_circuitWires.mpr ⟨g, hgb, hig⟩)
    rw [List.flatMap_cons, circuitDepth_append_of_disjoint hdisj_head]
    exact max_le (hD a (List.mem_cons_self ..))
      (ih (fun b hb => hD b (List.mem_cons_of_mem a hb)) hl)

/-- Every circuit whose gates have positive arity has size at most `N * circuitDepth C`. -/
theorem length_le_mul_circuitDepth {N : ℕ} (C : Circuit N) (hpos : ∀ g ∈ C, 0 < g.arity) :
    C.length ≤ N * circuitDepth C := by
  have hsum : ∀ (w : Fin N → ℕ),
      (∑ i : Fin N, w i) + C.length ≤ ∑ i : Fin N, C.foldl stepWireDepths w i := by
    induction C with
    | nil => intro w; simp
    | cons g C ih =>
      intro w
      have hg : 0 < g.arity := hpos g (List.mem_cons_self ..)
      have hC : ∀ g' ∈ C, 0 < g'.arity := fun g' hg' => hpos g' (List.mem_cons_of_mem g hg')
      have hi₀ : g.wires ⟨0, hg⟩ ∈ wireSet g := mem_wireSet.mpr ⟨⟨0, hg⟩, rfl⟩
      have hstep_sum : (∑ i : Fin N, w i) + 1 ≤ ∑ i : Fin N, stepWireDepths w g i := by
        have hlt : w (g.wires ⟨0, hg⟩) + 1 ≤ stepWireDepths w g (g.wires ⟨0, hg⟩) := by
          dsimp only [stepWireDepths]
          rw [ite_eq_left hi₀]
          exact Nat.add_le_add_right (Finset.le_sup (f := w) hi₀) 1
        have hrest : ∑ i ∈ Finset.univ.erase (g.wires ⟨0, hg⟩), w i ≤
            ∑ i ∈ Finset.univ.erase (g.wires ⟨0, hg⟩), stepWireDepths w g i :=
          Finset.sum_le_sum fun i _ => le_stepWireDepths w g i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (g.wires ⟨0, hg⟩)),
          ← Finset.add_sum_erase _ (stepWireDepths w g) (Finset.mem_univ (g.wires ⟨0, hg⟩))]
        omega
      have hrec := ih hC (stepWireDepths w g)
      simp only [List.length_cons, List.foldl_cons]
      omega
  have h0 := hsum (fun _ => 0)
  simp only [Finset.sum_const_zero, zero_add] at h0
  calc C.length ≤ ∑ i : Fin N, wireDepths C i := h0
    _ ≤ ∑ _i : Fin N, circuitDepth C :=
        Finset.sum_le_sum fun i _ => wireDepths_le_circuitDepth C i
    _ = N * circuitDepth C := by simp

/-! ### Valid schedules and depth preservation under circuit reversal -/

/-- A time assignment `t : Fin C.length → ℕ` is a valid parallel schedule for `C` if any two
gates sharing a wire are scheduled in strictly increasing order. -/
def IsValidSchedule {N : ℕ} (C : Circuit N) (t : Fin C.length → ℕ) : Prop :=
  ∀ i j : Fin C.length, i < j → ¬ Disjoint (wireSet (C.get i)) (wireSet (C.get j)) → t i < t j

/-- Existence of an ASAP valid schedule bounded by `circuitDepth C`. -/
theorem exists_validSchedule_lt_circuitDepth {N : ℕ} (C : Circuit N)
    (hpos : ∀ g ∈ C, 0 < g.arity) :
    ∃ t : Fin C.length → ℕ, IsValidSchedule C t ∧ ∀ i, t i < circuitDepth C := by
  suffices h : ∀ (C : Circuit N), (∀ g ∈ C, 0 < g.arity) →
      ∃ t : Fin C.length → ℕ, IsValidSchedule C t ∧
        (∀ i, ∀ q ∈ wireSet (C.get i), t i + 1 ≤ wireDepths C q) ∧
        (∀ q, (∀ i, q ∉ wireSet (C.get i)) → wireDepths C q = 0) ∧
        (∀ q, ∃ s, wireDepths C q = s ∧ (s = 0 ∨ ∃ i, q ∈ wireSet (C.get i) ∧ t i + 1 = s)) by
    obtain ⟨t, hsched, hle, _, _⟩ := h C hpos
    refine ⟨t, hsched, fun i => ?_⟩
    have hg : 0 < (C.get i).arity := hpos (C.get i) (List.get_mem C i)
    have hq : (C.get i).wires ⟨0, hg⟩ ∈ wireSet (C.get i) := mem_wireSet.mpr ⟨⟨0, hg⟩, rfl⟩
    have h1 := hle i _ hq
    have h2 : wireDepths C ((C.get i).wires ⟨0, hg⟩) ≤ circuitDepth C :=
      wireDepths_le_circuitDepth C _
    omega
  intro C
  induction C using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun _ _ => rfl, fun _ => ⟨0, rfl, Or.inl rfl⟩⟩
  | append_singleton C g ih =>
    intro hpos
    have hCpos : ∀ g' ∈ C, 0 < g'.arity := fun g' hg' =>
      hpos g' (List.mem_append_left [g] hg')
    obtain ⟨tC, hschedC, hleC, hzeroC, hexC⟩ := ih hCpos
    let tLast := (wireSet g).sup (wireDepths C)
    let t : Fin (C ++ [g]).length → ℕ := fun idx =>
      if hlt : idx.val < C.length then tC ⟨idx.val, hlt⟩ else tLast
    have hget_lt : ∀ (idx : Fin (C ++ [g]).length) (hlt : idx.val < C.length),
        (C ++ [g]).get idx = C.get ⟨idx.val, hlt⟩ := fun idx hlt => by
      simp [List.get_eq_getElem, List.getElem_append_left hlt]
    have hget_last : ∀ (idx : Fin (C ++ [g]).length), ¬ idx.val < C.length →
        (C ++ [g]).get idx = g := fun idx hge => by
      have heq : idx.val = C.length := by
        have := idx.isLt; simp only [List.length_append, List.length_singleton] at this; omega
      simp [List.get_eq_getElem, heq]
    have hwd : wireDepths (C ++ [g]) = stepWireDepths (wireDepths C) g := by
      simp [wireDepths, List.foldl_append]
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · intro i j hij hnd
      by_cases hj : j.val < C.length
      · have hi : i.val < C.length := lt_trans hij hj
        simp only [t, hi, hj, ↓reduceDIte]
        rw [hget_lt i hi, hget_lt j hj] at hnd
        exact hschedC ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hnd
      · have hi : i.val < C.length := by
          have := j.isLt; simp only [List.length_append, List.length_singleton] at this; omega
        simp only [t, hi, hj, ↓reduceDIte]
        rw [hget_lt i hi, hget_last j hj] at hnd
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨q, hqi, hqg⟩ := hnd
        have h1 := hleC ⟨i.val, hi⟩ q hqi
        have h2 : wireDepths C q ≤ tLast := Finset.le_sup (f := wireDepths C) hqg
        omega
    · intro i q hq
      rw [hwd]
      by_cases hi : i.val < C.length
      · simp only [t, hi, ↓reduceDIte]
        rw [hget_lt i hi] at hq
        exact le_trans (hleC ⟨i.val, hi⟩ q hq) (le_stepWireDepths _ g q)
      · simp only [t, hi, ↓reduceDIte]
        rw [hget_last i hi] at hq
        simp [stepWireDepths, hq, tLast]
    · intro q hq
      rw [hwd]
      have hqg : q ∉ wireSet g := by
        have := hq ⟨C.length, by simp⟩
        rwa [hget_last ⟨C.length, by simp⟩ (lt_irrefl _)] at this
      have hqC : ∀ i : Fin C.length, q ∉ wireSet (C.get i) := fun i => by
        have hlt_len : i.val < (C ++ [g]).length := by
          simp only [List.length_append, List.length_singleton]; omega
        have := hq ⟨i.val, hlt_len⟩
        rwa [hget_lt ⟨i.val, hlt_len⟩ i.isLt] at this
      simp [stepWireDepths, hqg, hzeroC q hqC]
    · intro q
      rw [hwd]
      by_cases hqg : q ∈ wireSet g
      · refine ⟨tLast + 1, by simp [stepWireDepths, hqg, tLast], Or.inr ?_⟩
        refine ⟨⟨C.length, by simp⟩, ?_, ?_⟩
        · rwa [hget_last ⟨C.length, by simp⟩ (lt_irrefl _)]
        · simp [t]
      · obtain ⟨s, hs, hor⟩ := hexC q
        refine ⟨s, by simp [stepWireDepths, hqg, hs], ?_⟩
        rcases hor with rfl | ⟨i, hqi, hti⟩
        · exact Or.inl rfl
        · have hlt_len : i.val < (C ++ [g]).length := by
            simp only [List.length_append, List.length_singleton]; omega
          refine Or.inr ⟨⟨i.val, hlt_len⟩, ?_, ?_⟩
          · rwa [hget_lt ⟨i.val, hlt_len⟩ i.isLt]
          · simp [t, i.isLt, hti]

/-- If `C` admits a valid schedule with all times `< D`, then `circuitDepth C ≤ D`. -/
theorem circuitDepth_le_of_validSchedule {N : ℕ} (C : Circuit N) {D : ℕ}
    (t : Fin C.length → ℕ) (hsched : IsValidSchedule C t) (hbound : ∀ i, t i < D) :
    circuitDepth C ≤ D := by
  suffices h : ∀ (C : Circuit N) (t : Fin C.length → ℕ),
      IsValidSchedule C t → (∀ i, t i < D) →
      (∀ q, wireDepths C q = 0 ∨
        ∃ i : Fin C.length, q ∈ wireSet (C.get i) ∧ wireDepths C q ≤ t i + 1) by
    refine Finset.sup_le fun q _ => ?_
    rcases h C t hsched hbound q with h0 | ⟨i, _, hi⟩
    · omega
    · have := hbound i; omega
  intro C
  induction C using List.reverseRecOn with
  | nil => intro _ _ _ q; exact Or.inl rfl
  | append_singleton C g ih =>
    intro t hsched hbound
    have hlt_len : ∀ i : Fin C.length, i.val < (C ++ [g]).length := fun i => by
      simp only [List.length_append, List.length_singleton]; omega
    have hget_lt : ∀ (i : Fin C.length),
        (C ++ [g]).get ⟨i.val, hlt_len i⟩ = C.get i := fun i => by
      simp [List.get_eq_getElem, List.getElem_append_left i.isLt]
    have hget_last : (C ++ [g]).get ⟨C.length, by simp⟩ = g := by
      simp [List.get_eq_getElem]
    let tC : Fin C.length → ℕ := fun i => t ⟨i.val, hlt_len i⟩
    have hschedC : IsValidSchedule C tC := fun i j hij hnd =>
      hsched ⟨i.val, hlt_len i⟩ ⟨j.val, hlt_len j⟩ hij (by rwa [hget_lt i, hget_lt j])
    have hboundC : ∀ i, tC i < D := fun i => hbound ⟨i.val, hlt_len i⟩
    have hC := ih tC hschedC hboundC
    intro q
    have hwd : wireDepths (C ++ [g]) q = stepWireDepths (wireDepths C) g q := by
      simp [wireDepths, List.foldl_append]
    rw [hwd]
    by_cases hqg : q ∈ wireSet g
    · right
      refine ⟨⟨C.length, by simp⟩, by rwa [hget_last], ?_⟩
      dsimp only [stepWireDepths]
      rw [ite_eq_left hqg]
      refine Nat.add_le_add_right (Finset.sup_le fun r hr => ?_) 1
      rcases hC r with h0 | ⟨i, hri, hle⟩
      · omega
      · have hlt : t ⟨i.val, hlt_len i⟩ < t ⟨C.length, by simp⟩ :=
          hsched ⟨i.val, hlt_len i⟩ ⟨C.length, by simp⟩ i.isLt
            (by rw [hget_lt i, hget_last]; exact Finset.not_disjoint_iff.mpr ⟨r, hri, hr⟩)
        dsimp only [tC] at hle
        omega
    · dsimp only [stepWireDepths]
      rw [ite_eq_right hqg]
      rcases hC q with h0 | ⟨i, hqi, hle⟩
      · exact Or.inl h0
      · exact Or.inr ⟨⟨i.val, hlt_len i⟩, by rwa [hget_lt i], hle⟩

/-- Reversing a circuit of positive-arity gates preserves its circuit depth. -/
theorem circuitDepth_reverse {N : ℕ} (C : Circuit N) (hpos : ∀ g ∈ C, 0 < g.arity) :
    circuitDepth C.reverse = circuitDepth C := by
  have hle : ∀ (C : Circuit N), (∀ g ∈ C, 0 < g.arity) →
      circuitDepth C.reverse ≤ circuitDepth C := by
    intro C hposC
    obtain ⟨t, hsched, hbound⟩ := exists_validSchedule_lt_circuitDepth C hposC
    let revIdx : Fin C.reverse.length → Fin C.length := fun i =>
      ⟨C.length - 1 - i.val, by
        have := i.isLt; simp only [List.length_reverse] at this; omega⟩
    let t' : Fin C.reverse.length → ℕ := fun i => circuitDepth C - 1 - t (revIdx i)
    refine circuitDepth_le_of_validSchedule C.reverse t' ?_ ?_
    · intro i j hij hnd
      have hrev_lt : revIdx j < revIdx i := by
        change (revIdx j).val < (revIdx i).val
        have hi := i.isLt; have hj := j.isLt
        simp only [List.length_reverse] at hi hj
        change C.length - 1 - j.val < C.length - 1 - i.val
        omega
      have hget_rev : ∀ k : Fin C.reverse.length, C.reverse.get k = C.get (revIdx k) := fun k => by
        simp [List.get_eq_getElem, List.getElem_reverse, revIdx]
      rw [hget_rev i, hget_rev j] at hnd
      have hnd' : ¬ Disjoint (wireSet (C.get (revIdx j))) (wireSet (C.get (revIdx i))) :=
        fun hd => hnd hd.symm
      have hlt := hsched (revIdx j) (revIdx i) hrev_lt hnd'
      have hb := hbound (revIdx i)
      dsimp only [t']
      omega
    · intro i
      have hb := hbound (revIdx i)
      dsimp only [t']
      omega
  apply le_antisymm
  · exact hle C hpos
  · have hpos' : ∀ g ∈ C.reverse, 0 < g.arity := fun g hg => hpos g (List.mem_reverse.mp hg)
    simpa using hle C.reverse hpos'

/-! ### Clean-ancilla implementation and Boolean oracles (Definitions 1–4) -/

/-- Appending `m` zero ancilla bits to an `N`-bit string. -/
def padZero (N m : ℕ) (x : Fin N → Bool) : Fin (N + m) → Bool :=
  Fin.append x (fun _ => false)

/-- `padZero` is injective. -/
theorem padZero_injective (N m : ℕ) : Function.Injective (padZero N m) := by
  intro x y h
  funext i
  have hi := congrFun h (Fin.castAdd m i)
  simpa [padZero, Fin.append_left] using hi

/-- The linear isometric embedding `|ψ⟩ ↦ |ψ⟩ ⊗ |0^m⟩` of `Qubits N` into `Qubits (N + m)`. -/
noncomputable def embedAncilla (N m : ℕ) : Qubits N →ₗᵢ[ℂ] Qubits (N + m) :=
  let f : Qubits N → Qubits (N + m) := fun ψ =>
    WithLp.toLp 2 fun z : Fin (N + m) → Bool =>
      if (∀ j : Fin m, z (Fin.natAdd N j) = false) then ψ.ofLp (fun i => z (Fin.castAdd m i))
      else 0
  { toFun := f
    map_add' := fun ψ₁ ψ₂ => by
      ext z; simp only [f, WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
    map_smul' := fun c ψ => by
      ext z; simp only [f, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> simp
    norm_map' := fun ψ => by
      change ‖f ψ‖ = ‖ψ‖
      have hsq : ‖f ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        let e : (Fin (N + m) → Bool) ≃ (Fin N → Bool) × (Fin m → Bool) :=
          (Fin.appendEquiv N m).symm
        have hstep : (∑ z : Fin (N + m) → Bool, ‖(f ψ).ofLp z‖ ^ 2) =
            ∑ p : (Fin N → Bool) × (Fin m → Bool),
              ‖if (∀ j : Fin m, p.2 j = false) then ψ.ofLp p.1 else (0 : ℂ)‖ ^ 2 :=
          Fintype.sum_equiv e _ _ fun z => by
            dsimp only [f, e, Fin.appendEquiv]
            rfl
        rw [hstep, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (fun _ : Fin m => false)]
        · simp
        · intro b _ hb
          have hnot : ¬ ∀ j : Fin m, b j = false := fun h => hb (funext h)
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      nlinarith [norm_nonneg ψ, norm_nonneg (f ψ)] }

/-- `embedAncilla` maps `|x⟩` to `|x⟩ ⊗ |0^m⟩ = |padZero N m x⟩`. -/
@[simp] theorem embedAncilla_ket (N m : ℕ) (x : Fin N → Bool) :
    embedAncilla N m (ket x) = ket (padZero N m x) := by
  ext z
  simp only [embedAncilla, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, ket_apply]
  by_cases hz : z = padZero N m x
  · subst hz
    have h1 : ∀ j : Fin m, padZero N m x (Fin.natAdd N j) = false := fun j => by
      simp [padZero, Fin.append_right]
    have h2 : (fun i => padZero N m x (Fin.castAdd m i)) = x := funext fun i => by
      simp [padZero, Fin.append_left]
    simp [h1, h2]
  · simp only [hz, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso
      apply hz
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [padZero, Fin.append_left]
        exact congrFun h2 i
      · rw [padZero, Fin.append_right]
        exact h1 j
    · rfl
    · rfl

/-- **Definition 4 (Implementation with `m` clean ancilla, `main.tex:165-169`)**:
A unitary `U` on `N` qubits is implemented with `m` clean ancilla by `C : Circuit (N + m)` if
`C (|ψ⟩ ⊗ |0^m⟩) = (U |ψ⟩) ⊗ |0^m⟩` for every `N`-qubit state `|ψ⟩`. -/
def ImplementsWithAncilla {N m : ℕ} (U : unitaryGroup (Fin N → Bool) ℂ)
    (C : Circuit (N + m)) : Prop :=
  ∀ ψ : Qubits N, Circuit.eval C (embedAncilla N m ψ) = embedAncilla N m (unitaryEquiv U ψ)

/-- Checking `ImplementsWithAncilla` on computational basis states suffices by linearity. -/
theorem implementsWithAncilla_iff_ket {N m : ℕ} (U : unitaryGroup (Fin N → Bool) ℂ)
    (C : Circuit (N + m)) :
    ImplementsWithAncilla U C ↔
      ∀ x : Fin N → Bool,
        Circuit.eval C (ket (padZero N m x)) = embedAncilla N m (unitaryEquiv U (ket x)) := by
  constructor
  · intro h x
    simpa [embedAncilla_ket] using h (ket x)
  · intro h ψ
    rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [map_smul, embedAncilla_ket, h x]

/-- The involutive permutation `|x⟩|t⟩ ↦ |x⟩|t ⊕ f(x)⟩` for a Boolean function
`f : {0,1}^n → {0,1}^b`. -/
def booleanOraclePerm {n b : ℕ} (f : (Fin n → Bool) → (Fin b → Bool)) :
    Equiv.Perm (Fin (n + b) → Bool) :=
  Function.Involutive.toPerm
    (fun z =>
      Fin.append (fun i : Fin n => z (Fin.castAdd b i))
        (fun j : Fin b => xor (z (Fin.natAdd n j)) (f (fun i => z (Fin.castAdd b i)) j)))
    (by
      intro z
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp [Fin.append_left]
      · simp [Fin.append_right])

/-- `booleanOraclePerm f` applied to `Fin.append x t`. -/
@[simp] theorem booleanOraclePerm_append {n b : ℕ} (f : (Fin n → Bool) → (Fin b → Bool))
    (x : Fin n → Bool) (t : Fin b → Bool) :
    booleanOraclePerm f (Fin.append x t) = Fin.append x (fun j => xor (t j) (f x j)) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · change Fin.append (fun i => Fin.append x t (Fin.castAdd b i))
      (fun j => xor (Fin.append x t (Fin.natAdd n j))
        (f (fun i => Fin.append x t (Fin.castAdd b i)) j)) (Fin.castAdd b i) = _
    simp [Fin.append_left]
  · change Fin.append (fun i => Fin.append x t (Fin.castAdd b i))
      (fun j => xor (Fin.append x t (Fin.natAdd n j))
        (f (fun i => Fin.append x t (Fin.castAdd b i)) j)) (Fin.natAdd n j) = _
    simp [Fin.append_right]

/-- **Definition 1 (Boolean oracle, `main.tex:146-150`)**:
The unitary operator `|x⟩|t⟩ ↦ |x⟩|t ⊕ f(x)⟩` of a total Boolean function
`f : {0,1}^n → {0,1}^b`. -/
noncomputable def booleanOracleUnitary {n b : ℕ} (f : (Fin n → Bool) → (Fin b → Bool)) :
    unitaryGroup (Fin (n + b) → Bool) ℂ :=
  Gate.ofPerm (booleanOraclePerm f)

/-- A circuit `C : Circuit (n + b + m)` implements the Boolean oracle of `f` with `m` clean
ancilla. -/
def ImplementsBooleanOracle {n b m : ℕ} (f : (Fin n → Bool) → (Fin b → Bool))
    (C : Circuit (n + b + m)) : Prop :=
  ImplementsWithAncilla (booleanOracleUnitary f) C

/-- Basis-state characterization of `ImplementsBooleanOracle`. -/
theorem implementsBooleanOracle_iff {n b m : ℕ} (f : (Fin n → Bool) → (Fin b → Bool))
    (C : Circuit (n + b + m)) :
    ImplementsBooleanOracle f C ↔
      ∀ (x : Fin n → Bool) (t : Fin b → Bool),
        Circuit.eval C (ket (padZero (n + b) m (Fin.append x t))) =
          ket (padZero (n + b) m (Fin.append x (fun j => xor (t j) (f x j)))) := by
  rw [ImplementsBooleanOracle, implementsWithAncilla_iff_ket]
  have hket : ∀ z : Fin (n + b) → Bool,
      unitaryEquiv (booleanOracleUnitary f) (ket z) = ket (booleanOraclePerm f z) := by
    intro z
    ext y
    simp [booleanOracleUnitary, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      Gate.ofPerm_apply, ket_apply]
  constructor
  · intro h x t
    simpa [hket, embedAncilla_ket, booleanOraclePerm_append] using h (Fin.append x t)
  · intro h z
    have hz : z = Fin.append (fun i => z (Fin.castAdd b i)) (fun j => z (Fin.natAdd n j)) := by
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
    rw [hz, hket, embedAncilla_ket, booleanOraclePerm_append]
    exact h _ _

/-- **Definition 2 (Partial Boolean function well-formedness, `main.tex:152-156`)**:
`f : {0,1}^n → {0,1,*}^b` has effective input `X ⊆ {0,1}^n` when `f(x) ∈ {0,1}^b` for `x ∈ X`
and `f(x) = *^b` for `x ∉ X`. -/
def IsPartialBooleanFun {n b : ℕ} (X : Finset (Fin n → Bool))
    (f : (Fin n → Bool) → (Fin b → Option Bool)) : Prop :=
  (∀ x ∈ X, ∀ j : Fin b, (f x j).isSome = true) ∧
  (∀ x ∉ X, ∀ j : Fin b, f x j = none)

/-- **Definition 2 (Partial Boolean oracle, `main.tex:152-156`)**:
A circuit `C : Circuit (n + b + m)` implements the partial Boolean oracle of `f` on effective
support `X` with `m` clean ancilla if `C |x⟩|t⟩|0^m⟩ = |x⟩|t ⊕ f(x)⟩|0^m⟩` for all `x ∈ X`. -/
def ImplementsPartialBooleanOracle {n b m : ℕ} (X : Finset (Fin n → Bool))
    (f : (Fin n → Bool) → (Fin b → Option Bool)) (C : Circuit (n + b + m)) : Prop :=
  ∀ x ∈ X, ∀ t : Fin b → Bool,
    Circuit.eval C (ket (padZero (n + b) m (Fin.append x t))) =
      ket (padZero (n + b) m (Fin.append x (fun j => xor (t j) ((f x j).getD false))))

/-- **Definition 3 (Sparse Boolean function, `main.tex:158-162`)**:
A total Boolean function `f : {0,1}^n → {0,1}` has true input set `X`. -/
def IsSparseBooleanFun {n : ℕ} (X : Finset (Fin n → Bool)) (f : (Fin n → Bool) → Bool) : Prop :=
  Finset.univ.filter (fun x => f x = true) = X

/-- **Definition 3 (Sparse Boolean oracle, `main.tex:158-162`)**:
A circuit `C : Circuit (n + 1 + m)` implements the 1-bit Boolean oracle of `f`. -/
def ImplementsSparseBooleanOracle {n m : ℕ} (f : (Fin n → Bool) → Bool)
    (C : Circuit (n + 1 + m)) : Prop :=
  ImplementsBooleanOracle (fun x (_ : Fin 1) => f x) C

/-! ### Classical reversible actions and elementary placed gates -/

/-- A circuit `C : Circuit N` computes a classical basis transformation `φ`. -/
def ComputesClassical {N : ℕ} (C : Circuit N) (φ : (Fin N → Bool) → Fin N → Bool) : Prop :=
  ∀ x : Fin N → Bool, Circuit.eval C (ket x) = ket (φ x)

/-- The empty circuit computes the identity transformation. -/
theorem computesClassical_nil {N : ℕ} : ComputesClassical ([] : Circuit N) id := fun x => by
  simp

/-- Sequential composition of classical circuits composes their basis actions. -/
theorem computesClassical_append {N : ℕ} {C₁ C₂ : Circuit N} {φ₁ φ₂ : (Fin N → Bool) → Fin N → Bool}
    (h₁ : ComputesClassical C₁ φ₁) (h₂ : ComputesClassical C₂ φ₂) :
    ComputesClassical (C₁ ++ C₂) (φ₂ ∘ φ₁) := fun x => by
  rw [Circuit.eval_append, h₁ x, h₂ (φ₁ x)]
  rfl

/-- Wire-remapping a classical circuit acts by `glue e (φ (x ∘ e)) x`. -/
theorem computesClassical_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) {C : Circuit m}
    {φ : (Fin m → Bool) → Fin m → Bool} (h : ComputesClassical C φ) :
    ComputesClassical (Circuit.mapWires e C) (fun x => glue e (φ (x ∘ e)) x) := by
  intro x
  ext y
  rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, ket_apply]
  have hmat : ∀ u v : Fin m → Bool,
      (Circuit.matrix C : Matrix _ _ ℂ) u v = if u = φ v then 1 else 0 := fun u v => by
    rw [← Circuit.eval_ket_apply, h v, ket_apply]
  rw [hmat]
  by_cases hA : AgreeOff e y x
  · rw [ite_eq_left hA]
    have hiff : y ∘ e = φ (x ∘ e) ↔ y = glue e (φ (x ∘ e)) x := by
      constructor
      · intro hye
        rw [← hye, glue_comp_of_agreeOff hA]
      · rintro rfl
        exact glue_comp e _ x
    exact if_congr hiff rfl rfl
  · rw [ite_eq_right hA]
    have hne : y ≠ glue e (φ (x ∘ e)) x := by
      rintro rfl
      exact hA (agreeOff_glue e _ x)
    rw [ite_eq_right hne]

/-- Reversing a circuit over `nctGateSet` implements the inverse unitary matrix. -/
theorem matrix_reverse_of_isOver_nct {N : ℕ} {C : Circuit N} (h : Circuit.IsOver nctGateSet C) :
    Circuit.matrix C.reverse * Circuit.matrix C = 1 := by
  induction C with
  | nil => simp
  | cons g C ih =>
    have hg : ⟨g.arity, g.gate⟩ ∈ nctGateSet := h g (List.mem_cons_self ..)
    have hC : Circuit.IsOver nctGateSet C := fun g' hg' => h g' (List.mem_cons_of_mem g hg')
    have hg_sq : g.matrix * g.matrix = 1 := by
      simp only [PlacedGate.matrix, ← map_mul, mul_self_of_mem_nctGateSet hg, map_one]
    simp only [List.reverse_cons, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil,
      one_mul]
    calc g.matrix * Circuit.matrix C.reverse * (Circuit.matrix C * g.matrix)
        = g.matrix * (Circuit.matrix C.reverse * Circuit.matrix C) * g.matrix := by group
      _ = g.matrix * 1 * g.matrix := by rw [ih hC]
      _ = 1 := by rw [mul_one, hg_sq]

/-- Reversing a classical circuit over `nctGateSet` computes the inverse bijection. -/
theorem computesClassical_reverse {N : ℕ} {C : Circuit N} {φ ψ : (Fin N → Bool) → Fin N → Bool}
    (hOver : Circuit.IsOver nctGateSet C) (hC : ComputesClassical C φ) (hinv : ∀ x, φ (ψ x) = x) :
    ComputesClassical C.reverse ψ := by
  intro x
  have h1 : Circuit.eval C.reverse (Circuit.eval C (ket (ψ x))) = ket (ψ x) := by
    rw [← Circuit.eval_append, Circuit.eval, Circuit.matrix_append,
      matrix_reverse_of_isOver_nct hOver, unitaryEquiv_one]
  rwa [hC (ψ x), hinv x] at h1

/-- Classical circuits computing `φ` are necessarily injective on basis states. -/
theorem computesClassical_injective {N : ℕ} {C : Circuit N} {φ : (Fin N → Bool) → Fin N → Bool}
    (hC : ComputesClassical C φ) : Function.Injective φ := by
  intro x y hxy
  have hket : ket x = ket y := (Circuit.eval C).injective (by rw [hC x, hC y, hxy])
  have h1 := congrFun (congrArg WithLp.ofLp hket) x
  by_cases h : x = y
  · exact h
  · simp [ket_apply, h] at h1

/-- Classical circuits computing `φ` are bijective on `Fin N → Bool`. -/
theorem computesClassical_bijective {N : ℕ} {C : Circuit N} {φ : (Fin N → Bool) → Fin N → Bool}
    (hC : ComputesClassical C φ) : Function.Bijective φ :=
  Finite.injective_iff_bijective.mp (computesClassical_injective hC)

/-- A classical circuit `C` over `nctGateSet` always admits a left-and-right inverse `φ⁻¹`
computed by `C.reverse`. -/
theorem exists_computesClassical_reverse {N : ℕ} {C : Circuit N}
    {φ : (Fin N → Bool) → Fin N → Bool} (hOver : Circuit.IsOver nctGateSet C)
    (hC : ComputesClassical C φ) :
    ∃ ψ : (Fin N → Bool) → Fin N → Bool,
      (∀ x, ψ (φ x) = x) ∧ (∀ x, φ (ψ x) = x) ∧ ComputesClassical C.reverse ψ := by
  let e := Equiv.ofBijective φ (computesClassical_bijective hC)
  exact ⟨e.symm, e.symm_apply_apply, e.apply_symm_apply,
    computesClassical_reverse hOver hC e.apply_symm_apply⟩

/-- Conjugating a classical circuit `M` by `C` and `C.reverse` computes `φ⁻¹ ∘ τ ∘ φ`. -/
theorem computesClassical_conjugate {N : ℕ} {C M : Circuit N}
    {φ ψ τ : (Fin N → Bool) → Fin N → Bool}
    (hOver : Circuit.IsOver nctGateSet C) (hC : ComputesClassical C φ) (hinv : ∀ x, φ (ψ x) = x)
    (hM : ComputesClassical M τ) :
    ComputesClassical (C ++ M ++ C.reverse) (fun x => ψ (τ (φ x))) :=
  computesClassical_append (computesClassical_append hC hM)
    (computesClassical_reverse hOver hC hinv)

/-- Lifting `ComputesClassical` to `ImplementsWithAncilla` for any permutation unitary
`Gate.ofPerm σ`. -/
theorem implementsWithAncilla_of_computesClassical {N m : ℕ} {C : Circuit (N + m)}
    {φ : (Fin (N + m) → Bool) → Fin (N + m) → Bool} (hC : ComputesClassical C φ)
    (σ : Equiv.Perm (Fin N → Bool))
    (hact : ∀ x : Fin N → Bool, φ (padZero N m x) = padZero N m (σ x)) :
    ImplementsWithAncilla (Gate.ofPerm σ) C := by
  rw [implementsWithAncilla_iff_ket]
  intro x
  have hket : unitaryEquiv (Gate.ofPerm σ) (ket x) = ket (σ x) := by
    ext y
    simp [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Gate.ofPerm_apply, ket_apply]
  rw [hC, hact, hket, embedAncilla_ket]

/-- Placed `NOT` gate on wire `a`. -/
noncomputable def notGate {N : ℕ} (a : Fin N) : PlacedGate N :=
  ⟨1, Gate.not, ⟨fun _ => a, fun i j _ => Subsingleton.elim i j⟩⟩

/-- Placed `CNOT` gate with control `c` and target `t`. -/
noncomputable def cnotGate {N : ℕ} (c t : Fin N) (h : c ≠ t) : PlacedGate N :=
  ⟨2, Gate.cnot, ⟨![c, t], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩⟩

/-- Placed `Toffoli` gate with controls `c₁, c₂` and target `t`. -/
noncomputable def toffoliGate {N : ℕ} (c₁ c₂ t : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t)
    (h₂t : c₂ ≠ t) : PlacedGate N :=
  ⟨3, Gate.toffoli, ⟨![c₁, c₂, t], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩⟩

/-- `[notGate a]` lies in `nctGateSet`. -/
theorem isOver_notGate {N : ℕ} (a : Fin N) :
    Circuit.IsOver nctGateSet ([notGate a] : Circuit N) := by
  intro g hg; rcases List.mem_singleton.mp hg with rfl; exact not_mem_nctGateSet

/-- `[cnotGate c t h]` lies in `nctGateSet`. -/
theorem isOver_cnotGate {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    Circuit.IsOver nctGateSet ([cnotGate c t h] : Circuit N) := by
  intro g hg; rcases List.mem_singleton.mp hg with rfl; exact cnot_mem_nctGateSet

/-- `[toffoliGate c₁ c₂ t ...]` lies in `nctGateSet`. -/
theorem isOver_toffoliGate {N : ℕ} (c₁ c₂ t : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t)
    (h₂t : c₂ ≠ t) :
    Circuit.IsOver nctGateSet ([toffoliGate c₁ c₂ t h₁₂ h₁t h₂t] : Circuit N) := by
  intro g hg; rcases List.mem_singleton.mp hg with rfl; exact toffoli_mem_nctGateSet

/-- Arity of `notGate a` is `1`. -/
@[simp] theorem arity_notGate {N : ℕ} (a : Fin N) : (notGate a).arity = 1 := by
  unfold notGate; rfl

/-- Arity of `cnotGate c t h` is `2`. -/
@[simp] theorem arity_cnotGate {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    (cnotGate c t h).arity = 2 := by
  unfold cnotGate; rfl

/-- Arity of `toffoliGate c₁ c₂ t ...` is `3`. -/
@[simp] theorem arity_toffoliGate {N : ℕ} (c₁ c₂ t : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t)
    (h₂t : c₂ ≠ t) : (toffoliGate c₁ c₂ t h₁₂ h₁t h₂t).arity = 3 := by
  unfold toffoliGate; rfl

/-- The placed gate `notGate a` belongs to `nctGateSet`. -/
theorem notGate_mem_nctGateSet {N : ℕ} (a : Fin N) :
    (⟨(notGate a).arity, (notGate a).gate⟩ : Σ k, Gate k) ∈ nctGateSet :=
  not_mem_nctGateSet

/-- The placed gate `cnotGate c t h` belongs to `nctGateSet`. -/
theorem cnotGate_mem_nctGateSet {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    (⟨(cnotGate c t h).arity, (cnotGate c t h).gate⟩ : Σ k, Gate k) ∈ nctGateSet :=
  cnot_mem_nctGateSet

/-- The placed gate `toffoliGate c₁ c₂ t ...` belongs to `nctGateSet`. -/
theorem toffoliGate_mem_nctGateSet {N : ℕ} (c₁ c₂ t : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t)
    (h₂t : c₂ ≠ t) :
    (⟨(toffoliGate c₁ c₂ t h₁₂ h₁t h₂t).arity, (toffoliGate c₁ c₂ t h₁₂ h₁t h₂t).gate⟩ :
      Σ k, Gate k) ∈ nctGateSet :=
  toffoli_mem_nctGateSet

/-- Unfolding characterization of `CircuitsDisjoint`. -/
theorem circuitsDisjoint_iff {N : ℕ} (C₁ C₂ : Circuit N) :
    CircuitsDisjoint C₁ C₂ ↔ Disjoint (circuitWires C₁) (circuitWires C₂) := by
  rfl

/-- Unfolding characterization of `IsValidSchedule`. -/
theorem isValidSchedule_iff {N : ℕ} (C : Circuit N) (t : Fin C.length → ℕ) :
    IsValidSchedule C t ↔
      ∀ i j : Fin C.length, i < j →
        ¬ Disjoint (wireSet (C.get i)) (wireSet (C.get j)) → t i < t j := by
  rfl

/-- Unfolding characterization of `padZero`. -/
theorem padZero_apply (N m : ℕ) (x : Fin N → Bool) (i : Fin (N + m)) :
    padZero N m x i = if h : i.val < N then x ⟨i.val, h⟩ else false := by
  unfold padZero
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- Unfolding characterization of `IsPartialBooleanFun`. -/
theorem isPartialBooleanFun_iff {n b : ℕ} (X : Finset (Fin n → Bool))
    (f : (Fin n → Bool) → (Fin b → Option Bool)) :
    IsPartialBooleanFun X f ↔
      (∀ x ∈ X, ∀ j : Fin b, (f x j).isSome = true) ∧
      (∀ x ∉ X, ∀ j : Fin b, f x j = none) := by
  rfl

/-- Unfolding characterization of `ImplementsPartialBooleanOracle`. -/
theorem implementsPartialBooleanOracle_iff {n b m : ℕ} (X : Finset (Fin n → Bool))
    (f : (Fin n → Bool) → (Fin b → Option Bool)) (C : Circuit (n + b + m)) :
    ImplementsPartialBooleanOracle X f C ↔
      ∀ x ∈ X, ∀ t : Fin b → Bool,
        Circuit.eval C (ket (padZero (n + b) m (Fin.append x t))) =
          ket (padZero (n + b) m (Fin.append x (fun j => xor (t j) ((f x j).getD false)))) := by
  rfl

/-- Unfolding characterization of `IsSparseBooleanFun`. -/
theorem isSparseBooleanFun_iff {n : ℕ} (X : Finset (Fin n → Bool)) (f : (Fin n → Bool) → Bool) :
    IsSparseBooleanFun X f ↔ Finset.univ.filter (fun x => f x = true) = X := by
  rfl

/-- Unfolding characterization of `ImplementsSparseBooleanOracle`. -/
theorem implementsSparseBooleanOracle_iff {n m : ℕ} (f : (Fin n → Bool) → Bool)
    (C : Circuit (n + 1 + m)) :
    ImplementsSparseBooleanOracle f C ↔
      ImplementsBooleanOracle (fun x (_ : Fin 1) => f x) C := by
  rfl

/-- Unfolding characterization of `ComputesClassical`. -/
theorem computesClassical_iff {N : ℕ} {C : Circuit N} {φ : (Fin N → Bool) → Fin N → Bool} :
    ComputesClassical C φ ↔ ∀ x : Fin N → Bool, Circuit.eval C (ket x) = ket (φ x) := by
  rfl

/-- Applying `ComputesClassical` to a basis state `ket x`. -/
theorem ComputesClassical.eval {N : ℕ} {C : Circuit N} {φ : (Fin N → Bool) → Fin N → Bool}
    (h : ComputesClassical C φ) (x : Fin N → Bool) : Circuit.eval C (ket x) = ket (φ x) := h x

/-- Classical action of `notGate a`. -/
theorem computesClassical_notGate {N : ℕ} (a : Fin N) :
    ComputesClassical [notGate a] (fun x => Function.update x a (!x a)) := by
  intro x
  simp only [Circuit.eval_cons, Circuit.eval_nil, notGate, Gate.not, Gate.ofInvolutive]
  have hup : ∀ z : Fin 1 → Bool,
      (fun _ : Fin 1 => !z 0) = Function.update z 0 (!z 0) := fun z => by
    funext i; fin_cases i; simp
  exact PlacedGate.eval_ofPerm_ket_of_update
    (Function.Involutive.toPerm (fun x : Fin 1 → Bool => fun _ => !x 0)
      (fun x => by funext i; fin_cases i; simp))
    ⟨fun _ => a, fun i j _ => Subsingleton.elim i j⟩ 0 (fun z => !z 0) hup x

/-- Classical action of `cnotGate c t h`. -/
theorem computesClassical_cnotGate {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    ComputesClassical [cnotGate c t h] (fun x => Function.update x t (xor (x t) (x c))) := by
  intro x
  simp only [Circuit.eval_cons, Circuit.eval_nil, cnotGate, Gate.cnot, Gate.ofInvolutive]
  exact PlacedGate.eval_ofPerm_ket_of_update
    (Function.Involutive.toPerm (fun z : Fin 2 → Bool => Function.update z 1 (z 1 ^^ z 0))
      (fun z => by funext i; fin_cases i <;> simp [Function.update]))
    ⟨![c, t], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
    1 (fun z => z 1 ^^ z 0) (fun _ => rfl) x

/-- Classical action of `toffoliGate c₁ c₂ t ...`. -/
theorem computesClassical_toffoliGate {N : ℕ} (c₁ c₂ t : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t)
    (h₂t : c₂ ≠ t) :
    ComputesClassical [toffoliGate c₁ c₂ t h₁₂ h₁t h₂t]
      (fun x => Function.update x t (xor (x t) (x c₁ && x c₂))) := by
  intro x
  simp only [Circuit.eval_cons, Circuit.eval_nil, toffoliGate, Gate.toffoli, Gate.ofInvolutive]
  exact PlacedGate.eval_ofPerm_ket_of_update
    (Function.Involutive.toPerm
      (fun z : Fin 3 → Bool => Function.update z 2 (z 2 ^^ (z 0 && z 1)))
      (fun z => by funext i; fin_cases i <;> simp [Function.update]))
    ⟨![c₁, c₂, t], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
    2 (fun z => z 2 ^^ (z 0 && z 1)) (fun _ => rfl) x

/-- `wireSet` of `notGate a` is `{a}`. -/
@[simp] theorem wireSet_notGate {N : ℕ} (a : Fin N) : wireSet (notGate a) = {a} := by
  ext i
  simp only [mem_wireSet, Finset.mem_singleton, notGate]
  constructor
  · rintro ⟨j, rfl⟩; rfl
  · rintro rfl; exact ⟨0, rfl⟩

/-- `wireSet` of `cnotGate c t h` is `{c, t}`. -/
@[simp] theorem wireSet_cnotGate {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    wireSet (cnotGate c t h) = {c, t} := by
  ext i
  simp only [mem_wireSet, Finset.mem_insert, Finset.mem_singleton, cnotGate]
  constructor
  · rintro ⟨j, rfl⟩; fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- `wireSet` of `toffoliGate c₁ c₂ t` is `{c₁, c₂, t}`. -/
@[simp] theorem wireSet_toffoliGate {N : ℕ} (c₁ c₂ t : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t)
    (h₂t : c₂ ≠ t) : wireSet (toffoliGate c₁ c₂ t h₁₂ h₁t h₂t) = {c₁, c₂, t} := by
  ext i
  simp only [mem_wireSet, Finset.mem_insert, Finset.mem_singleton, toffoliGate]
  constructor
  · rintro ⟨j, rfl⟩; fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- A 3-CNOT SWAP circuit exchanging wires `a` and `b`. -/
noncomputable def swapCircuit {N : ℕ} (a b : Fin N) (h : a ≠ b) : Circuit N :=
  [cnotGate a b h, cnotGate b a h.symm, cnotGate a b h]

/-- `swapCircuit` uses only gates from `nctGateSet`. -/
theorem isOver_swapCircuit {N : ℕ} (a b : Fin N) (h : a ≠ b) :
    Circuit.IsOver nctGateSet (swapCircuit a b h) := by
  intro g hg
  simp only [swapCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> exact cnot_mem_nctGateSet

/-- `swapCircuit a b h` swaps the bits on wires `a` and `b` and fixes all other wires. -/
theorem computesClassical_swapCircuit {N : ℕ} (a b : Fin N) (h : a ≠ b) :
    ComputesClassical (swapCircuit a b h) (fun x => x ∘ Equiv.swap a b) := by
  have h1 := computesClassical_cnotGate a b h
  have h2 := computesClassical_cnotGate b a h.symm
  have h12 := computesClassical_append h1 h2
  have h123 := computesClassical_append h12 h1
  intro x
  have h123x : Circuit.eval (swapCircuit a b h) (ket x) =
      ket (Function.update
        (Function.update (Function.update x b (xor (x b) (x a))) a
          (xor (Function.update x b (xor (x b) (x a)) a)
            (Function.update x b (xor (x b) (x a)) b))) b
        (xor
          (Function.update (Function.update x b (xor (x b) (x a))) a
            (xor (Function.update x b (xor (x b) (x a)) a)
              (Function.update x b (xor (x b) (x a)) b)) b)
          (Function.update (Function.update x b (xor (x b) (x a))) a
            (xor (Function.update x b (xor (x b) (x a)) a)
              (Function.update x b (xor (x b) (x a)) b)) a))) := h123 x
  rw [h123x]
  congr 1
  funext i
  by_cases hia : i = a
  · subst hia
    simp only [Function.update_apply, h, ↓reduceIte, h.symm, Function.comp_apply,
      Equiv.swap_apply_left]
    cases x i <;> cases x b <;> rfl
  · by_cases hib : i = b
    · subst hib
      simp only [Function.update_apply, h, h.symm, ↓reduceIte, Function.comp_apply,
        Equiv.swap_apply_right]
      cases x a <;> cases x i <;> rfl
    · simp [Function.update_apply, hia, hib, Equiv.swap_apply_of_ne_of_ne]

/-- `swapCircuit` has size `3` and depth at most `3`. -/
theorem swapCircuit_resources {N : ℕ} (a b : Fin N) (h : a ≠ b) :
    (swapCircuit a b h).length = 3 ∧ circuitDepth (swapCircuit a b h) ≤ 3 := by
  refine ⟨rfl, ?_⟩
  have h1 : circuitDepth [cnotGate a b h] = 1 := circuitDepth_singleton _ (by simp [cnotGate])
  have h2 : circuitDepth [cnotGate b a h.symm] = 1 :=
    circuitDepth_singleton _ (by simp [cnotGate])
  change circuitDepth ([cnotGate a b h] ++ ([cnotGate b a h.symm] ++ [cnotGate a b h])) ≤ 3
  calc circuitDepth ([cnotGate a b h] ++ ([cnotGate b a h.symm] ++ [cnotGate a b h]))
      ≤ circuitDepth [cnotGate a b h] +
          circuitDepth ([cnotGate b a h.symm] ++ [cnotGate a b h]) :=
        circuitDepth_append_le _ _
    _ ≤ 1 + (circuitDepth [cnotGate b a h.symm] + circuitDepth [cnotGate a b h]) := by
        linarith [h1, circuitDepth_append_le [cnotGate b a h.symm] [cnotGate a b h]]
    _ = 3 := by rw [h1, h2]

/-! ### Optimal size and depth for Section 3 lower bounds -/

/-- A circuit `C : Circuit (n + b + m)` over finite gate set `G` implements a Boolean function
`f : {0,1}^n → {0,1}^b` with `m` clean ancilla and size at most `s`. -/
def HasSizeAtMost {n b : ℕ} (G : Finset (Σ k, Gate k)) (f : (Fin n → Bool) → (Fin b → Bool))
    (m s : ℕ) : Prop :=
  ∃ C : Circuit (n + b + m), Circuit.IsOver (G : Set (Σ k, Gate k)) C ∧
    ImplementsBooleanOracle f C ∧ C.length ≤ s

/-- A circuit `C : Circuit (n + b + m)` over finite gate set `G` implements a Boolean function
`f : {0,1}^n → {0,1}^b` with `m` clean ancilla and depth at most `d`. -/
def HasDepthAtMost {n b : ℕ} (G : Finset (Σ k, Gate k)) (f : (Fin n → Bool) → (Fin b → Bool))
    (m d : ℕ) : Prop :=
  ∃ C : Circuit (n + b + m), Circuit.IsOver (G : Set (Σ k, Gate k)) C ∧
    ImplementsBooleanOracle f C ∧ circuitDepth C ≤ d

/-- A circuit `C : Circuit (n + b + m)` over finite gate set `G` implements a partial Boolean
function `f` on effective support `X` with `m` clean ancilla and size at most `s`. -/
def HasPartialSizeAtMost {n b : ℕ} (G : Finset (Σ k, Gate k)) (X : Finset (Fin n → Bool))
    (f : (Fin n → Bool) → (Fin b → Option Bool)) (m s : ℕ) : Prop :=
  ∃ C : Circuit (n + b + m), Circuit.IsOver (G : Set (Σ k, Gate k)) C ∧
    ImplementsPartialBooleanOracle X f C ∧ C.length ≤ s

/-- A circuit `C : Circuit (n + b + m)` over finite gate set `G` implements a partial Boolean
function `f` on effective support `X` with `m` clean ancilla and depth at most `d`. -/
def HasPartialDepthAtMost {n b : ℕ} (G : Finset (Σ k, Gate k)) (X : Finset (Fin n → Bool))
    (f : (Fin n → Bool) → (Fin b → Option Bool)) (m d : ℕ) : Prop :=
  ∃ C : Circuit (n + b + m), Circuit.IsOver (G : Set (Σ k, Gate k)) C ∧
    ImplementsPartialBooleanOracle X f C ∧ circuitDepth C ≤ d

/-- Unfolding characterization of `HasSizeAtMost`. -/
theorem hasSizeAtMost_iff {n b : ℕ} (G : Finset (Σ k, Gate k))
    (f : (Fin n → Bool) → (Fin b → Bool)) (m s : ℕ) :
    HasSizeAtMost G f m s ↔
      ∃ C : Circuit (n + b + m), Circuit.IsOver (G : Set (Σ k, Gate k)) C ∧
        ImplementsBooleanOracle f C ∧ C.length ≤ s := by
  rfl

/-- Unfolding characterization of `HasDepthAtMost`. -/
theorem hasDepthAtMost_iff {n b : ℕ} (G : Finset (Σ k, Gate k))
    (f : (Fin n → Bool) → (Fin b → Bool)) (m d : ℕ) :
    HasDepthAtMost G f m d ↔
      ∃ C : Circuit (n + b + m), Circuit.IsOver (G : Set (Σ k, Gate k)) C ∧
        ImplementsBooleanOracle f C ∧ circuitDepth C ≤ d := by
  rfl

/-- Unfolding characterization of `HasPartialSizeAtMost`. -/
theorem hasPartialSizeAtMost_iff {n b : ℕ} (G : Finset (Σ k, Gate k))
    (X : Finset (Fin n → Bool)) (f : (Fin n → Bool) → (Fin b → Option Bool)) (m s : ℕ) :
    HasPartialSizeAtMost G X f m s ↔
      ∃ C : Circuit (n + b + m), Circuit.IsOver (G : Set (Σ k, Gate k)) C ∧
        ImplementsPartialBooleanOracle X f C ∧ C.length ≤ s := by
  rfl

/-- Unfolding characterization of `HasPartialDepthAtMost`. -/
theorem hasPartialDepthAtMost_iff {n b : ℕ} (G : Finset (Σ k, Gate k))
    (X : Finset (Fin n → Bool)) (f : (Fin n → Bool) → (Fin b → Option Bool)) (m d : ℕ) :
    HasPartialDepthAtMost G X f m d ↔
      ∃ C : Circuit (n + b + m), Circuit.IsOver (G : Set (Σ k, Gate k)) C ∧
        ImplementsPartialBooleanOracle X f C ∧ circuitDepth C ≤ d := by
  rfl

/-- Optimal circuit size `S_G(f, m) ∈ ℕ∞` of a Boolean function `f` over `G` with `m` ancilla
(`⊤` if unimplementable over `G`). -/
noncomputable def optSize {n b : ℕ} (G : Finset (Σ k, Gate k))
    (f : (Fin n → Bool) → (Fin b → Bool)) (m : ℕ) : ENat := by
  classical
  exact if h : ∃ s, HasSizeAtMost G f m s then (Nat.find h : ENat) else ⊤

/-- Optimal circuit depth `D_G(f, m) ∈ ℕ∞` of a Boolean function `f` over `G` with `m` ancilla
(`⊤` if unimplementable over `G`). -/
noncomputable def optDepth {n b : ℕ} (G : Finset (Σ k, Gate k))
    (f : (Fin n → Bool) → (Fin b → Bool)) (m : ℕ) : ENat := by
  classical
  exact if h : ∃ d, HasDepthAtMost G f m d then (Nat.find h : ENat) else ⊤

/-- Optimal circuit size `S_G(f, m) ∈ ℕ∞` of a partial Boolean function `f` on `X` over `G`. -/
noncomputable def optPartialSize {n b : ℕ} (G : Finset (Σ k, Gate k))
    (X : Finset (Fin n → Bool)) (f : (Fin n → Bool) → (Fin b → Option Bool)) (m : ℕ) : ENat := by
  classical
  exact if h : ∃ s, HasPartialSizeAtMost G X f m s then (Nat.find h : ENat) else ⊤

/-- Optimal circuit depth `D_G(f, m) ∈ ℕ∞` of a partial Boolean function `f` on `X` over `G`. -/
noncomputable def optPartialDepth {n b : ℕ} (G : Finset (Σ k, Gate k))
    (X : Finset (Fin n → Bool)) (f : (Fin n → Bool) → (Fin b → Option Bool)) (m : ℕ) : ENat := by
  classical
  exact if h : ∃ d, HasPartialDepthAtMost G X f m d then (Nat.find h : ENat) else ⊤

/-- `optSize G f m ≤ s` iff `f` has a circuit over `G` of size at most `s`. -/
theorem optSize_le_iff {n b : ℕ} (G : Finset (Σ k, Gate k))
    (f : (Fin n → Bool) → (Fin b → Bool)) (m s : ℕ) :
    optSize G f m ≤ (s : ENat) ↔ HasSizeAtMost G f m s := by
  classical
  unfold optSize
  split_ifs with h
  · rw [Nat.cast_le]
    constructor
    · intro hle
      obtain ⟨C, h1, h2, h3⟩ := Nat.find_spec h
      exact ⟨C, h1, h2, h3.trans hle⟩
    · intro hs
      exact Nat.find_min' h hs
  · constructor
    · intro htop; exact absurd (top_le_iff.mp htop) (ENat.natCast_ne_top _)
    · intro hs; exact absurd ⟨s, hs⟩ h

/-- `optDepth G f m ≤ d` iff `f` has a circuit over `G` of depth at most `d`. -/
theorem optDepth_le_iff {n b : ℕ} (G : Finset (Σ k, Gate k))
    (f : (Fin n → Bool) → (Fin b → Bool)) (m d : ℕ) :
    optDepth G f m ≤ (d : ENat) ↔ HasDepthAtMost G f m d := by
  classical
  unfold optDepth
  split_ifs with h
  · rw [Nat.cast_le]
    constructor
    · intro hle
      obtain ⟨C, h1, h2, h3⟩ := Nat.find_spec h
      exact ⟨C, h1, h2, h3.trans hle⟩
    · intro hd
      exact Nat.find_min' h hd
  · constructor
    · intro htop; exact absurd (top_le_iff.mp htop) (ENat.natCast_ne_top _)
    · intro hd; exact absurd ⟨d, hd⟩ h

/-- `optPartialSize G X f m ≤ s` iff `f` has a partial-oracle circuit of size at most `s`. -/
theorem optPartialSize_le_iff {n b : ℕ} (G : Finset (Σ k, Gate k))
    (X : Finset (Fin n → Bool)) (f : (Fin n → Bool) → (Fin b → Option Bool)) (m s : ℕ) :
    optPartialSize G X f m ≤ (s : ENat) ↔ HasPartialSizeAtMost G X f m s := by
  classical
  unfold optPartialSize
  split_ifs with h
  · rw [Nat.cast_le]
    constructor
    · intro hle
      obtain ⟨C, h1, h2, h3⟩ := Nat.find_spec h
      exact ⟨C, h1, h2, h3.trans hle⟩
    · intro hs
      exact Nat.find_min' h hs
  · constructor
    · intro htop; exact absurd (top_le_iff.mp htop) (ENat.natCast_ne_top _)
    · intro hs; exact absurd ⟨s, hs⟩ h

/-- `optPartialDepth G X f m ≤ d` iff `f` has a partial-oracle circuit of depth at most `d`. -/
theorem optPartialDepth_le_iff {n b : ℕ} (G : Finset (Σ k, Gate k))
    (X : Finset (Fin n → Bool)) (f : (Fin n → Bool) → (Fin b → Option Bool)) (m d : ℕ) :
    optPartialDepth G X f m ≤ (d : ENat) ↔ HasPartialDepthAtMost G X f m d := by
  classical
  unfold optPartialDepth
  split_ifs with h
  · rw [Nat.cast_le]
    constructor
    · intro hle
      obtain ⟨C, h1, h2, h3⟩ := Nat.find_spec h
      exact ⟨C, h1, h2, h3.trans hle⟩
    · intro hd
      exact Nat.find_min' h hd
  · constructor
    · intro htop; exact absurd (top_le_iff.mp htop) (ENat.natCast_ne_top _)
    · intro hd; exact absurd ⟨d, hd⟩ h

end Papers.arxiv_2607_28402
