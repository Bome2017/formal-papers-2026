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

public import Papers.arxiv_2603_16527.CircuitDepth
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Classical Reversible Layered Circuits and Barenco Dirty-Ancilla `MCX`

This module provides a classical-reversible layered circuit abstraction (`ClassicalGate`,
`ClassicalLayer`, `ClassicalCircuit`) compiling directly into `LayeredCircuit` (hence
`Cslib.Quantum.Circuit`), together with wire-embedding (`mapWires`), parallel composition
(`parallel`), and Barenco Lemma 7.2 linear-depth dirty-ancilla `MCX` (`mcxDirty`).

## Main definitions

* `Papers.arxiv_2603_16527.ClassicalGate`, `ClassicalLayer`, `ClassicalCircuit`: layered
  classical reversible circuits over `{X, CNOT, Toffoli}` compiling to `LayeredCircuit`.
* `Papers.arxiv_2603_16527.allTrue`: Boolean conjunction of a list of wire values.
* `Papers.arxiv_2603_16527.mcxDirty`: Barenco Lemma 7.2 dirty-ancilla `MCX` of linear
  depth and size.

## Main results

* `Papers.arxiv_2603_16527.ClassicalCircuit.eval_toLayeredCircuit_ket`: exact quantum basis
  compilation `C.toLayeredCircuit.eval (ket s) = ket (C.run s)`.
* `Papers.arxiv_2603_16527.mcxDirty_spec`: exact basis action, linear depth, and linear size
  of `mcxDirty`.
-/

public section

namespace Papers.arxiv_2603_16527

open Cslib.Quantum

/-! ### Classical reversible layered circuits -/

/-- A primitive classical reversible gate (`X`, `CNOT`, or `Toffoli`) on `n` qubits. -/
inductive ClassicalGate (n : ℕ) where
  /-- Single-qubit NOT gate on wire `q`. -/
  | x (q : Fin n)
  /-- Controlled-NOT gate with control `c` and target `t`. -/
  | cnot (c t : Fin n) (h : c ≠ t)
  /-- Toffoli (`CCX`) gate with controls `c₁, c₂` and target `t`. -/
  | toffoli (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)

namespace ClassicalGate

/-- The target wire modified by a classical gate. -/
def target {n : ℕ} : ClassicalGate n → Fin n
  | .x q => q
  | .cnot _ t _ => t
  | .toffoli _ _ t _ _ _ => t

/-- The finite set of wires touched by a classical gate. -/
def wireSet {n : ℕ} : ClassicalGate n → Finset (Fin n)
  | .x q => {q}
  | .cnot c t _ => {c, t}
  | .toffoli c₁ c₂ t _ _ _ => {c₁, c₂, t}

/-- Target wire belongs to `wireSet`. -/
theorem target_mem_wireSet {n : ℕ} (g : ClassicalGate n) : g.target ∈ g.wireSet := by
  cases g <;> simp [target, wireSet]

@[simp] theorem target_x {n : ℕ} (q : Fin n) : (ClassicalGate.x q).target = q := by rfl
@[simp] theorem target_cnot {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (ClassicalGate.cnot c t h).target = t := by rfl
@[simp] theorem target_toffoli {n : ℕ} (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t)
    (h₂t : c₂ ≠ t) : (ClassicalGate.toffoli c₁ c₂ t h₁₂ h₁t h₂t).target = t := by rfl

@[simp] theorem wireSet_x {n : ℕ} (q : Fin n) : (ClassicalGate.x q).wireSet = {q} := by rfl
@[simp] theorem wireSet_cnot {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (ClassicalGate.cnot c t h).wireSet = {c, t} := by rfl
@[simp] theorem wireSet_toffoli {n : ℕ} (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t)
    (h₂t : c₂ ≠ t) : (ClassicalGate.toffoli c₁ c₂ t h₁₂ h₁t h₂t).wireSet = {c₁, c₂, t} := by rfl

/-- Classical basis-state action of a gate. -/
def step {n : ℕ} : ClassicalGate n → (Fin n → Bool) → (Fin n → Bool)
  | .x q, s => Function.update s q (!s q)
  | .cnot c t _, s => Function.update s t (s t ^^ s c)
  | .toffoli c₁ c₂ t _ _ _, s => Function.update s t (s t ^^ (s c₁ && s c₂))

@[simp] theorem step_x {n : ℕ} (q : Fin n) (s : Fin n → Bool) :
    (ClassicalGate.x q).step s = Function.update s q (!s q) := by rfl
@[simp] theorem step_cnot {n : ℕ} (c t : Fin n) (h : c ≠ t) (s : Fin n → Bool) :
    (ClassicalGate.cnot c t h).step s = Function.update s t (s t ^^ s c) := by rfl
@[simp] theorem step_toffoli {n : ℕ} (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t)
    (h₂t : c₂ ≠ t) (s : Fin n → Bool) :
    (ClassicalGate.toffoli c₁ c₂ t h₁₂ h₁t h₂t).step s =
      Function.update s t (s t ^^ (s c₁ && s c₂)) := by rfl

/-- Every classical gate is an involution on computational basis strings. -/
theorem step_involutive {n : ℕ} (g : ClassicalGate n) (s : Fin n → Bool) :
    g.step (g.step s) = s := by
  cases g with
  | x q =>
    ext j; by_cases hj : j = q <;> simp [step, hj]
  | cnot c t h =>
    ext j; by_cases hj : j = t
    · subst hj; simp [step, h]
    · simp [step, hj]
  | toffoli c₁ c₂ t h₁₂ h₁t h₂t =>
    ext j; by_cases hj : j = t
    · subst hj; simp [step, h₁t, h₂t]
    · simp [step, hj]

/-- A classical gate does not modify wires other than its target. -/
theorem step_of_ne_target {n : ℕ} (g : ClassicalGate n) (s : Fin n → Bool) {q : Fin n}
    (hq : q ≠ g.target) : g.step s q = s q := by
  cases g <;> simp only [step, target] at hq ⊢ <;> exact Function.update_of_ne hq _ _

/-- A classical gate does not modify wires outside its `wireSet`. -/
theorem step_of_not_mem_wireSet {n : ℕ} (g : ClassicalGate n) (s : Fin n → Bool) {q : Fin n}
    (hq : q ∉ g.wireSet) : g.step s q = s q :=
  step_of_ne_target g s (fun h => hq (h ▸ target_mem_wireSet g))

/-- Compile a `ClassicalGate` into a `Cslib.Quantum.PlacedGate`. -/
noncomputable def toPlaced {n : ℕ} : ClassicalGate n → PlacedGate n
  | .x q => placedX q
  | .cnot c t h => placedCNOT c t h
  | .toffoli c₁ c₂ t h₁₂ h₁t h₂t => placedToffoli c₁ c₂ t h₁₂ h₁t h₂t

/-- Every `ClassicalGate` compiles to a primitive gate of arity at most `3`. -/
theorem arity_toPlaced_le {n : ℕ} (g : ClassicalGate n) : g.toPlaced.arity ≤ 3 := by
  cases g <;> simp [toPlaced]

/-- Every wire of `g.toPlaced` belongs to `g.wireSet`. -/
theorem toPlaced_wires_mem_wireSet {n : ℕ} (g : ClassicalGate n)
    (i : Fin g.toPlaced.arity) : g.toPlaced.wires i ∈ g.wireSet := by
  cases g with
  | x q =>
    exact Finset.mem_singleton.mpr (placedX_wires q i)
  | cnot c t h =>
    simp only [toPlaced, wireSet, Finset.mem_insert, Finset.mem_singleton]
    exact placedCNOT_wires_mem c t h i
  | toffoli c₁ c₂ t h₁₂ h₁t h₂t =>
    simp only [toPlaced, wireSet, Finset.mem_insert, Finset.mem_singleton]
    exact placedToffoli_wires_mem c₁ c₂ t h₁₂ h₁t h₂t i

/-- Disjoint `wireSet`s imply `PlacedGateDisjoint`. -/
theorem disjoint_toPlaced {n : ℕ} {g₁ g₂ : ClassicalGate n}
    (h : Disjoint g₁.wireSet g₂.wireSet) :
    PlacedGateDisjoint g₁.toPlaced g₂.toPlaced := by
  rw [placedGateDisjoint_iff]
  intro i j hij
  have h1 := toPlaced_wires_mem_wireSet g₁ i
  have h2 := toPlaced_wires_mem_wireSet g₂ j
  rw [hij] at h1
  exact Finset.disjoint_left.mp h h1 h2

/-- Quantum evaluation of `g.toPlaced` on `|s⟩` equals `|g.step s⟩`. -/
theorem eval_toPlaced_ket {n : ℕ} (g : ClassicalGate n) (s : Fin n → Bool) :
    g.toPlaced.eval (ket s) = ket (g.step s) := by
  cases g with
  | x q => exact eval_placedX_ket q s
  | cnot c t h => exact eval_placedCNOT_ket c t h s
  | toffoli c₁ c₂ t h₁₂ h₁t h₂t => exact eval_placedToffoli_ket c₁ c₂ t h₁₂ h₁t h₂t s

/-- Disjoint classical gates commute on basis strings. -/
theorem step_comm_of_disjoint {n : ℕ} {g₁ g₂ : ClassicalGate n}
    (h : Disjoint g₁.wireSet g₂.wireSet) (s : Fin n → Bool) :
    g₁.step (g₂.step s) = g₂.step (g₁.step s) := by
  have h1 : g₁.target ∉ g₂.wireSet := Finset.disjoint_left.mp h (target_mem_wireSet g₁)
  have h2 : g₂.target ∉ g₁.wireSet := Finset.disjoint_right.mp h (target_mem_wireSet g₂)
  have hne : g₁.target ≠ g₂.target := fun heq => h1 (heq ▸ target_mem_wireSet g₂)
  ext q
  by_cases hq1 : q = g₁.target
  · subst hq1
    rw [step_of_ne_target g₂ _ hne]
    cases g₁ with
    | x a =>
      have ha : a ∉ g₂.wireSet := h1
      have hstep : ∀ st : Fin n → Bool, (x a).step st (x a).target = !st a := fun _ => by
        simp [step, target]
      rw [hstep, hstep, step_of_not_mem_wireSet g₂ s ha]
    | cnot c t hct =>
      have hc : c ∉ g₂.wireSet := Finset.disjoint_left.mp h (by simp [wireSet])
      have ht : t ∉ g₂.wireSet := h1
      have hstep : ∀ st : Fin n → Bool, (cnot c t hct).step st (cnot c t hct).target =
          (st t ^^ st c) := fun _ => by simp [step, target]
      rw [hstep, hstep, step_of_not_mem_wireSet g₂ s hc, step_of_not_mem_wireSet g₂ s ht]
    | toffoli c₁ c₂ t h₁₂ h₁t h₂t =>
      have hc1 : c₁ ∉ g₂.wireSet := Finset.disjoint_left.mp h (by simp [wireSet])
      have hc2 : c₂ ∉ g₂.wireSet := Finset.disjoint_left.mp h (by simp [wireSet])
      have ht : t ∉ g₂.wireSet := h1
      have hstep : ∀ st : Fin n → Bool,
          (toffoli c₁ c₂ t h₁₂ h₁t h₂t).step st (toffoli c₁ c₂ t h₁₂ h₁t h₂t).target =
            (st t ^^ (st c₁ && st c₂)) := fun _ => by simp [step, target]
      rw [hstep, hstep, step_of_not_mem_wireSet g₂ s hc1, step_of_not_mem_wireSet g₂ s hc2,
        step_of_not_mem_wireSet g₂ s ht]
  · by_cases hq2 : q = g₂.target
    · subst hq2
      rw [step_of_ne_target g₁ _ hne.symm]
      cases g₂ with
      | x a =>
        have ha : a ∉ g₁.wireSet := h2
        have hstep : ∀ st : Fin n → Bool, (x a).step st (x a).target = !st a := fun _ => by
          simp [step, target]
        rw [hstep, hstep, step_of_not_mem_wireSet g₁ s ha]
      | cnot c t hct =>
        have hc : c ∉ g₁.wireSet := Finset.disjoint_right.mp h (by simp [wireSet])
        have ht : t ∉ g₁.wireSet := h2
        have hstep : ∀ st : Fin n → Bool, (cnot c t hct).step st (cnot c t hct).target =
            (st t ^^ st c) := fun _ => by simp [step, target]
        rw [hstep, hstep, step_of_not_mem_wireSet g₁ s hc, step_of_not_mem_wireSet g₁ s ht]
      | toffoli c₁ c₂ t h₁₂ h₁t h₂t =>
        have hc1 : c₁ ∉ g₁.wireSet := Finset.disjoint_right.mp h (by simp [wireSet])
        have hc2 : c₂ ∉ g₁.wireSet := Finset.disjoint_right.mp h (by simp [wireSet])
        have ht : t ∉ g₁.wireSet := h2
        have hstep : ∀ st : Fin n → Bool,
            (toffoli c₁ c₂ t h₁₂ h₁t h₂t).step st (toffoli c₁ c₂ t h₁₂ h₁t h₂t).target =
              (st t ^^ (st c₁ && st c₂)) := fun _ => by simp [step, target]
        rw [hstep, hstep, step_of_not_mem_wireSet g₁ s hc1, step_of_not_mem_wireSet g₁ s hc2,
          step_of_not_mem_wireSet g₁ s ht]
    · rw [step_of_ne_target g₁ _ hq1, step_of_ne_target g₂ _ hq2,
        step_of_ne_target g₂ _ hq2, step_of_ne_target g₁ _ hq1]

/-- Embed a classical gate along an injective wire map `f : Fin m → Fin n`. -/
def mapWires {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f) :
    ClassicalGate m → ClassicalGate n
  | .x q => .x (f q)
  | .cnot c t h => .cnot (f c) (f t) (fun heq => h (hf heq))
  | .toffoli c₁ c₂ t h₁₂ h₁t h₂t =>
    .toffoli (f c₁) (f c₂) (f t) (fun h => h₁₂ (hf h)) (fun h => h₁t (hf h))
      (fun h => h₂t (hf h))

@[simp] theorem target_mapWires {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (g : ClassicalGate m) : (g.mapWires f hf).target = f g.target := by
  cases g <;> rfl

theorem wireSet_mapWires {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (g : ClassicalGate m) : (g.mapWires f hf).wireSet = g.wireSet.image f := by
  cases g <;> simp [mapWires, wireSet]

theorem step_mapWires_apply {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (g : ClassicalGate m) (s : Fin n → Bool) (q : Fin m) :
    (g.mapWires f hf).step s (f q) = g.step (s ∘ f) q := by
  cases g with
  | x u =>
    by_cases hqu : q = u
    · subst hqu; simp [mapWires, step]
    · have hfqu : f q ≠ f u := fun h => hqu (hf h)
      simp [mapWires, step, hqu, hfqu]
  | cnot c t h =>
    by_cases hqt : q = t
    · subst hqt; simp [mapWires, step]
    · have hfqt : f q ≠ f t := fun heq => hqt (hf heq)
      simp [mapWires, step, hqt, hfqt]
  | toffoli c₁ c₂ t h₁₂ h₁t h₂t =>
    by_cases hqt : q = t
    · subst hqt; simp [mapWires, step]
    · have hfqt : f q ≠ f t := fun heq => hqt (hf heq)
      simp [mapWires, step, hqt, hfqt]

theorem step_mapWires_of_not_range {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (g : ClassicalGate m) (s : Fin n → Bool) {q : Fin n} (hq : ∀ i, f i ≠ q) :
    (g.mapWires f hf).step s q = s q :=
  step_of_ne_target _ s (fun heq => hq g.target (by rw [← target_mapWires f hf g, heq]))

end ClassicalGate

/-- A parallel layer of pairwise wire-disjoint classical gates. -/
structure ClassicalLayer (n : ℕ) where
  /-- Gates in the layer. -/
  gates : List (ClassicalGate n)
  /-- Gates act on pairwise disjoint wire sets. -/
  disjoint : gates.Pairwise fun g₁ g₂ => Disjoint g₁.wireSet g₂.wireSet

namespace ClassicalLayer

/-- Compile a `ClassicalLayer` into a `GateLayer`. -/
noncomputable def toGateLayer {n : ℕ} (L : ClassicalLayer n) : GateLayer n :=
  ⟨L.gates.map ClassicalGate.toPlaced,
    fun g hg => by
      rcases List.mem_map.mp hg with ⟨cg, _, rfl⟩
      exact cg.arity_toPlaced_le,
    by
      rw [List.pairwise_map]
      exact L.disjoint.imp fun h => ClassicalGate.disjoint_toPlaced h⟩

/-- Classical execution of a layer. -/
def run {n : ℕ} (L : ClassicalLayer n) (s : Fin n → Bool) : Fin n → Bool :=
  L.gates.foldl (fun st g => g.step st) s

@[simp] theorem run_nil {n : ℕ}
    (h : ([] : List (ClassicalGate n)).Pairwise fun a b => Disjoint a.wireSet b.wireSet)
    (s : Fin n → Bool) : (ClassicalLayer.mk [] h).run s = s := by rfl

theorem run_cons {n : ℕ} (g : ClassicalGate n) (gs : List (ClassicalGate n))
    (h : (g :: gs).Pairwise fun a b => Disjoint a.wireSet b.wireSet) (s : Fin n → Bool) :
    (ClassicalLayer.mk (g :: gs) h).run s =
      (ClassicalLayer.mk gs (List.pairwise_cons.mp h).2).run (g.step s) := by rfl

theorem run_eq_of_gates_eq {n : ℕ} {L₁ L₂ : ClassicalLayer n} (h : L₁.gates = L₂.gates)
    (s : Fin n → Bool) : L₁.run s = L₂.run s := by
  cases L₁; cases L₂; cases h; rfl

/-- Reversed layer (exact inverse of `L`). -/
def reverse {n : ℕ} (L : ClassicalLayer n) : ClassicalLayer n :=
  ⟨L.gates.reverse, List.pairwise_reverse.mpr (L.disjoint.imp fun h => h.symm)⟩

/-- Reversing a layer inverts its classical action. -/
theorem run_reverse_run {n : ℕ} (L : ClassicalLayer n) (s : Fin n → Bool) :
    L.reverse.run (L.run s) = s := by
  have aux : ∀ (gs : List (ClassicalGate n)) (st : Fin n → Bool),
      gs.reverse.foldl (fun x g => g.step x) (gs.foldl (fun x g => g.step x) st) = st := by
    intro gs
    induction gs with
    | nil => intro st; rfl
    | cons g gs ih =>
      intro st
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil,
        ih, g.step_involutive]
  exact aux L.gates s

/-- Quantum evaluation of `L.toGateLayer` on `|s⟩` equals `|L.run s⟩`. -/
theorem eval_toGateLayer_ket {n : ℕ} (L : ClassicalLayer n) (s : Fin n → Bool) :
    Circuit.eval L.toGateLayer.gates (ket s) = ket (L.run s) := by
  have aux : ∀ (gs : List (ClassicalGate n)) (st : Fin n → Bool),
      Circuit.eval (gs.map ClassicalGate.toPlaced) (ket st) =
        ket (gs.foldl (fun x g => g.step x) st) := by
    intro gs
    induction gs with
    | nil => intro st; simp [Circuit.eval_nil]
    | cons g gs ih =>
      intro st
      rw [List.map_cons, Circuit.eval_cons, g.eval_toPlaced_ket, ih, List.foldl_cons]
  exact aux L.gates s

/-- A wire not targeted by any gate in `L` is unchanged by `L.run`. -/
theorem run_of_not_target {n : ℕ} (L : ClassicalLayer n) (s : Fin n → Bool) {q : Fin n}
    (hq : ∀ g ∈ L.gates, g.target ≠ q) : L.run s q = s q := by
  have aux : ∀ (gs : List (ClassicalGate n)) (st : Fin n → Bool),
      (∀ g ∈ gs, g.target ≠ q) → gs.foldl (fun x g => g.step x) st q = st q := by
    intro gs
    induction gs with
    | nil => intro st _; rfl
    | cons g gs ih =>
      intro st h
      rw [List.foldl_cons, ih _ (fun g' hg' => h g' (List.mem_cons_of_mem g hg')),
        g.step_of_ne_target st (Ne.symm (h g (List.mem_cons_self ..)))]
  exact aux L.gates s hq

/-- For any gate `g` in a disjoint layer `L`, `L.run s g.target = g.step s g.target`. -/
theorem run_target_of_mem {n : ℕ} (L : ClassicalLayer n) (s : Fin n → Bool)
    {g : ClassicalGate n} (hg : g ∈ L.gates) :
    L.run s g.target = g.step s g.target := by
  have aux : ∀ (gs : List (ClassicalGate n))
      (hp : gs.Pairwise fun a b => Disjoint a.wireSet b.wireSet)
      (st : Fin n → Bool), g ∈ gs →
      gs.foldl (fun x a => a.step x) st g.target = g.step st g.target := by
    intro gs
    induction gs with
    | nil => intro _ _ h; cases h
    | cons a gs ih =>
      intro hp st hmem
      rcases List.pairwise_cons.mp hp with ⟨ha_disj, hgs_p⟩
      rcases List.mem_cons.mp hmem with rfl | htail
      · rw [List.foldl_cons]
        have hnot : ∀ b ∈ gs, b.target ≠ g.target := by
          intro b hb heq
          exact Finset.disjoint_left.mp (ha_disj b hb) g.target_mem_wireSet
            (heq ▸ b.target_mem_wireSet)
        have hkeep : ∀ (bs : List (ClassicalGate n)) (st' : Fin n → Bool),
            (∀ b ∈ bs, b.target ≠ g.target) →
            bs.foldl (fun x b => b.step x) st' g.target = st' g.target := by
          intro bs; induction bs with
          | nil => intro st' _; rfl
          | cons b bs ihb =>
            intro st' hb
            rw [List.foldl_cons, ihb _ (fun b' hb' => hb b' (List.mem_cons_of_mem b hb')),
              b.step_of_ne_target st' (Ne.symm (hb b (List.mem_cons_self ..)))]
        exact hkeep gs (g.step st) hnot
      · rw [List.foldl_cons, ih hgs_p (a.step st) htail]
        have hdisj : Disjoint a.wireSet g.wireSet := ha_disj g htail
        have hcomm := ClassicalGate.step_comm_of_disjoint hdisj st
        have hne : g.target ≠ a.target := fun heq =>
          Finset.disjoint_left.mp hdisj (heq ▸ a.target_mem_wireSet) g.target_mem_wireSet
        rw [← hcomm, a.step_of_ne_target _ hne]
  exact aux L.gates L.disjoint s hg

/-- A single-gate classical layer. -/
def single {n : ℕ} (g : ClassicalGate n) : ClassicalLayer n :=
  ⟨[g], List.pairwise_singleton _ _⟩

@[simp] theorem gates_single {n : ℕ} (g : ClassicalGate n) : (single g).gates = [g] := by rfl
@[simp] theorem gates_reverse {n : ℕ} (L : ClassicalLayer n) :
    L.reverse.gates = L.gates.reverse := by rfl

/-- A parallel layer of `X` gates on a duplicate-free list of wires. -/
def xLayer {n : ℕ} (qs : List (Fin n)) (hnd : qs.Nodup) : ClassicalLayer n :=
  ⟨qs.map ClassicalGate.x, by
    rw [List.pairwise_map]
    exact hnd.imp fun {a b} hab => by simp [ClassicalGate.wireSet, hab]⟩

@[simp] theorem gates_xLayer {n : ℕ} (qs : List (Fin n)) (hnd : qs.Nodup) :
    (xLayer qs hnd).gates = qs.map ClassicalGate.x := by rfl

/-- Execution of `xLayer qs` flips exactly the wires in `qs`. -/
theorem run_xLayer {n : ℕ} (qs : List (Fin n)) (hnd : qs.Nodup) (s : Fin n → Bool) (q : Fin n) :
    (xLayer qs hnd).run s q = if q ∈ qs then !s q else s q := by
  by_cases hq : q ∈ qs
  · rw [ite_eq_left hq]
    have hmem : ClassicalGate.x q ∈ (xLayer qs hnd).gates :=
      List.mem_map.mpr ⟨q, hq, rfl⟩
    have := run_target_of_mem (xLayer qs hnd) s hmem
    simpa [ClassicalGate.target, ClassicalGate.step] using this
  · rw [ite_eq_right hq]
    apply run_of_not_target
    intro g hg
    rcases List.mem_map.mp hg with ⟨q', hq', rfl⟩
    intro heq
    exact hq (heq ▸ hq')

/-- Embed a classical layer along an injective wire map `f : Fin m → Fin n`. -/
def mapWires {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f) (L : ClassicalLayer m) :
    ClassicalLayer n :=
  ⟨L.gates.map (ClassicalGate.mapWires f hf), by
    rw [List.pairwise_map]
    exact L.disjoint.imp fun {a b} h => by
      rw [ClassicalGate.wireSet_mapWires, ClassicalGate.wireSet_mapWires, Finset.disjoint_left]
      intro q h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j, hj, hji⟩
      exact Finset.disjoint_left.mp h hi (hf hji ▸ hj)⟩

theorem run_mapWires_apply {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (L : ClassicalLayer m) (s : Fin n → Bool) (q : Fin m) :
    (L.mapWires f hf).run s (f q) = L.run (s ∘ f) q := by
  have aux : ∀ (gs : List (ClassicalGate m)) (st : Fin n → Bool),
      (gs.map (ClassicalGate.mapWires f hf)).foldl (fun x g => g.step x) st ∘ f =
        gs.foldl (fun x g => g.step x) (st ∘ f) := by
    intro gs
    induction gs with
    | nil => intro st; rfl
    | cons g gs ih =>
      intro st
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih]
      congr 1
      ext u
      exact g.step_mapWires_apply f hf st u
  exact congrFun (aux L.gates s) q

theorem run_mapWires_of_not_range {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (L : ClassicalLayer m) (s : Fin n → Bool) {q : Fin n} (hq : ∀ i, f i ≠ q) :
    (L.mapWires f hf).run s q = s q := by
  apply run_of_not_target
  intro g hg
  rcases List.mem_map.mp hg with ⟨g₀, _, rfl⟩
  rw [ClassicalGate.target_mapWires]
  exact hq g₀.target

end ClassicalLayer

/-- A sequential list of parallel classical gate layers. -/
structure ClassicalCircuit (n : ℕ) where
  /-- Sequence of parallel layers. -/
  layers : List (ClassicalLayer n)

namespace ClassicalCircuit

/-- Number of parallel layers (depth). -/
def depth {n : ℕ} (C : ClassicalCircuit n) : ℕ := C.layers.length

/-- Total number of primitive gates (size). -/
def size {n : ℕ} (C : ClassicalCircuit n) : ℕ :=
  (C.layers.flatMap ClassicalLayer.gates).length

/-- Empty classical circuit. -/
def empty (n : ℕ) : ClassicalCircuit n := ⟨[]⟩

/-- Single-layer classical circuit. -/
def ofLayer {n : ℕ} (L : ClassicalLayer n) : ClassicalCircuit n := ⟨[L]⟩

/-- Single-gate classical circuit. -/
def single {n : ℕ} (g : ClassicalGate n) : ClassicalCircuit n := ofLayer (ClassicalLayer.single g)

/-- Sequential composition of classical circuits. -/
def append {n : ℕ} (C D : ClassicalCircuit n) : ClassicalCircuit n := ⟨C.layers ++ D.layers⟩

/-- Exact inverse classical circuit (reversing layers and gates). -/
def reverse {n : ℕ} (C : ClassicalCircuit n) : ClassicalCircuit n :=
  ⟨C.layers.reverse.map ClassicalLayer.reverse⟩

/-- Classical execution of a layered classical circuit. -/
def run {n : ℕ} (C : ClassicalCircuit n) (s : Fin n → Bool) : Fin n → Bool :=
  C.layers.foldl (fun st L => L.run st) s

/-- Compile a `ClassicalCircuit` into a `LayeredCircuit`. -/
noncomputable def toLayeredCircuit {n : ℕ} (C : ClassicalCircuit n) : LayeredCircuit n :=
  LayeredCircuit.concat (C.layers.map fun L => LayeredCircuit.ofLayer L.toGateLayer)

@[simp] theorem depth_toLayeredCircuit {n : ℕ} (C : ClassicalCircuit n) :
    C.toLayeredCircuit.depth = C.depth := by
  rw [toLayeredCircuit, LayeredCircuit.depth_concat, depth]
  induction C.layers with
  | nil => simp
  | cons L ls ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, LayeredCircuit.depth_ofLayer, ih,
      List.length_cons]
    omega

@[simp] theorem size_toLayeredCircuit {n : ℕ} (C : ClassicalCircuit n) :
    C.toLayeredCircuit.size = C.size := by
  rw [toLayeredCircuit, LayeredCircuit.size_concat, size]
  induction C.layers with
  | nil => simp
  | cons L ls ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, LayeredCircuit.size_ofLayer,
      List.flatMap_cons, List.length_append, ih]
    simp [ClassicalLayer.toGateLayer]

@[simp] theorem layers_empty (n : ℕ) : (empty n).layers = [] := by rfl
@[simp] theorem layers_ofLayer {n : ℕ} (L : ClassicalLayer n) : (ofLayer L).layers = [L] := by rfl
@[simp] theorem layers_single {n : ℕ} (g : ClassicalGate n) :
    (single g).layers = [ClassicalLayer.single g] := by rfl
@[simp] theorem layers_append {n : ℕ} (C D : ClassicalCircuit n) :
    (C.append D).layers = C.layers ++ D.layers := by rfl
@[simp] theorem layers_reverse {n : ℕ} (C : ClassicalCircuit n) :
    C.reverse.layers = C.layers.reverse.map ClassicalLayer.reverse := by rfl

@[simp] theorem depth_empty (n : ℕ) : (empty n).depth = 0 := by rfl
@[simp] theorem size_empty (n : ℕ) : (empty n).size = 0 := by rfl
@[simp] theorem run_empty (n : ℕ) (s : Fin n → Bool) : (empty n).run s = s := by rfl

@[simp] theorem depth_ofLayer {n : ℕ} (L : ClassicalLayer n) : (ofLayer L).depth = 1 := by rfl
@[simp] theorem size_ofLayer {n : ℕ} (L : ClassicalLayer n) :
    (ofLayer L).size = L.gates.length := by simp [ofLayer, size]
@[simp] theorem run_ofLayer {n : ℕ} (L : ClassicalLayer n) (s : Fin n → Bool) :
    (ofLayer L).run s = L.run s := by rfl

@[simp] theorem depth_single {n : ℕ} (g : ClassicalGate n) : (single g).depth = 1 := by rfl
@[simp] theorem size_single {n : ℕ} (g : ClassicalGate n) : (single g).size = 1 := by rfl
@[simp] theorem run_single {n : ℕ} (g : ClassicalGate n) (s : Fin n → Bool) :
    (single g).run s = g.step s := by rfl

@[simp] theorem depth_append {n : ℕ} (C D : ClassicalCircuit n) :
    (C.append D).depth = C.depth + D.depth := List.length_append

@[simp] theorem size_append {n : ℕ} (C D : ClassicalCircuit n) :
    (C.append D).size = C.size + D.size := by simp [append, size]

@[simp] theorem run_append {n : ℕ} (C D : ClassicalCircuit n) (s : Fin n → Bool) :
    (C.append D).run s = D.run (C.run s) := List.foldl_append

@[simp] theorem depth_reverse {n : ℕ} (C : ClassicalCircuit n) :
    C.reverse.depth = C.depth := by simp [reverse, depth]

@[simp] theorem size_reverse {n : ℕ} (C : ClassicalCircuit n) :
    C.reverse.size = C.size := by
  have aux : ∀ ls : List (ClassicalLayer n),
      ((ls.reverse.map ClassicalLayer.reverse).flatMap ClassicalLayer.gates).length =
        (ls.flatMap ClassicalLayer.gates).length := by
    intro ls
    induction ls with
    | nil => simp
    | cons L ls ih =>
      rw [List.reverse_cons, List.map_append, List.map_singleton, List.flatMap_append,
        List.flatMap_singleton, List.flatMap_cons, List.length_append, List.length_append, ih]
      simp [ClassicalLayer.reverse, add_comm]
  exact aux C.layers

/-- `C.reverse` inverts `C.run`. -/
theorem run_reverse_run {n : ℕ} (C : ClassicalCircuit n) (s : Fin n → Bool) :
    C.reverse.run (C.run s) = s := by
  have aux : ∀ (ls : List (ClassicalLayer n)) (st : Fin n → Bool),
      (ls.reverse.map ClassicalLayer.reverse).foldl (fun x L => L.run x)
        (ls.foldl (fun x L => L.run x) st) = st := by
    intro ls
    induction ls with
    | nil => intro st; rfl
    | cons L ls ih =>
      intro st
      rw [List.reverse_cons, List.map_append, List.map_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_cons, List.foldl_nil, ih, L.run_reverse_run]
  exact aux C.layers s

/-- Quantum evaluation of `C.toLayeredCircuit` on `|s⟩` equals `|C.run s⟩`. -/
theorem eval_toLayeredCircuit_ket {n : ℕ} (C : ClassicalCircuit n) (s : Fin n → Bool) :
    C.toLayeredCircuit.eval (ket s) = ket (C.run s) := by
  rw [toLayeredCircuit, run]
  have aux : ∀ (ls : List (ClassicalLayer n)) (st : Fin n → Bool),
      (LayeredCircuit.concat (ls.map fun L => LayeredCircuit.ofLayer L.toGateLayer)).eval (ket st) =
        ket (ls.foldl (fun x L => L.run x) st) := by
    intro ls
    induction ls with
    | nil => intro st; simp
    | cons L ls ih =>
      intro st
      have hL : (LayeredCircuit.ofLayer L.toGateLayer).eval (ket st) = ket (L.run st) := by
        rw [LayeredCircuit.eval_eq_circuit_eval, LayeredCircuit.toCircuit_ofLayer,
          L.eval_toGateLayer_ket]
      rw [List.map_cons, LayeredCircuit.concat_cons, LayeredCircuit.eval_append, hL, ih,
        List.foldl_cons]
  exact aux C.layers s

/-- A wire not targeted by any gate in any layer of `C` is unchanged by `C.run`. -/
theorem run_of_not_target {n : ℕ} (C : ClassicalCircuit n) (s : Fin n → Bool) {q : Fin n}
    (hq : ∀ L ∈ C.layers, ∀ g ∈ L.gates, g.target ≠ q) : C.run s q = s q := by
  have aux : ∀ (ls : List (ClassicalLayer n)) (st : Fin n → Bool),
      (∀ L ∈ ls, ∀ g ∈ L.gates, g.target ≠ q) →
      ls.foldl (fun x L => L.run x) st q = st q := by
    intro ls
    induction ls with
    | nil => intro st _; rfl
    | cons L ls ih =>
      intro st h
      rw [List.foldl_cons, ih _ (fun L' hL' => h L' (List.mem_cons_of_mem L hL')),
        L.run_of_not_target st (h L (List.mem_cons_self ..))]
  exact aux C.layers s hq

/-- Updating a wire untouched by `C` commutes with `C.run`. -/
theorem run_update_of_not_mem {n : ℕ} (C : ClassicalCircuit n) {t : Fin n}
    (htw : ∀ L ∈ C.layers, ∀ a ∈ L.gates, t ∉ a.wireSet) (s : Fin n → Bool) (b : Bool) :
    C.run (Function.update s t b) = Function.update (C.run s) t b := by
  have hgate : ∀ (a : ClassicalGate n), t ∉ a.wireSet →
      ∀ (st : Fin n → Bool) (v : Bool),
      a.step (Function.update st t v) = Function.update (a.step st) t v := by
    intro a ha st v
    have hne : t ≠ a.target := fun h => ha (h ▸ a.target_mem_wireSet)
    ext q
    by_cases hqt : q = t
    · subst hqt
      rw [a.step_of_ne_target _ hne, Function.update_self, Function.update_self]
    · by_cases hqa : q = a.target
      · subst hqa
        rw [Function.update_of_ne hqt]
        cases a with
        | x u =>
          have hu : u ≠ t := fun h => ha (by simp [ClassicalGate.wireSet, h])
          simp [ClassicalGate.step, ClassicalGate.target, Function.update_of_ne hu]
        | cnot c u hcu =>
          have hc : c ≠ t := fun h => ha (by simp [ClassicalGate.wireSet, h])
          have hu : u ≠ t := fun h => ha (by simp [ClassicalGate.wireSet, h])
          simp [ClassicalGate.step, ClassicalGate.target, Function.update_of_ne hc,
            Function.update_of_ne hu]
        | toffoli c₁ c₂ u h₁₂ h₁u h₂u =>
          have hc1 : c₁ ≠ t := fun h => ha (by simp [ClassicalGate.wireSet, h])
          have hc2 : c₂ ≠ t := fun h => ha (by simp [ClassicalGate.wireSet, h])
          have hu : u ≠ t := fun h => ha (by simp [ClassicalGate.wireSet, h])
          simp [ClassicalGate.step, ClassicalGate.target, Function.update_of_ne hc1,
            Function.update_of_ne hc2, Function.update_of_ne hu]
      · rw [a.step_of_ne_target _ hqa, Function.update_of_ne hqt,
          Function.update_of_ne hqt, a.step_of_ne_target _ hqa]
  have hlayer : ∀ (L : ClassicalLayer n), (∀ a ∈ L.gates, t ∉ a.wireSet) →
      ∀ (st : Fin n → Bool) (v : Bool),
      L.run (Function.update st t v) = Function.update (L.run st) t v := by
    intro L hL
    have aux : ∀ (gs : List (ClassicalGate n)), (∀ a ∈ gs, t ∉ a.wireSet) →
        ∀ (st : Fin n → Bool) (v : Bool),
        gs.foldl (fun x a => a.step x) (Function.update st t v) =
          Function.update (gs.foldl (fun x a => a.step x) st) t v := by
      intro gs; induction gs with
      | nil => intro _ _ _; rfl
      | cons a gs ih =>
        intro h st v
        rw [List.foldl_cons, List.foldl_cons,
          hgate a (h a (List.mem_cons_self ..)),
          ih (fun a' ha' => h a' (List.mem_cons_of_mem a ha'))]
    exact aux L.gates hL
  have hcirc : ∀ (ls : List (ClassicalLayer n)),
      (∀ L ∈ ls, ∀ a ∈ L.gates, t ∉ a.wireSet) →
      ∀ (st : Fin n → Bool) (v : Bool),
      ls.foldl (fun x L => L.run x) (Function.update st t v) =
        Function.update (ls.foldl (fun x L => L.run x) st) t v := by
    intro ls; induction ls with
    | nil => intro _ _ _; rfl
    | cons L ls ih =>
      intro h st v
      rw [List.foldl_cons, List.foldl_cons,
        hlayer L (h L (List.mem_cons_self ..)),
        ih (fun L' hL' => h L' (List.mem_cons_of_mem L hL'))]
  exact hcirc C.layers htw s b

/-- Uncompute-sandwich helper for any middle circuit `Mid` that only updates wire `t`,
where `C` never touches `t`. -/
theorem run_sandwich_update {n : ℕ} (C Mid : ClassicalCircuit n) {t : Fin n}
    (htw : ∀ L ∈ C.layers, ∀ a ∈ L.gates, t ∉ a.wireSet)
    (s : Fin n → Bool) (b : Bool)
    (hMid : Mid.run (C.run s) = Function.update (C.run s) t b) :
    ((C.append Mid).append C.reverse).run s = Function.update s t b := by
  have htw_rev : ∀ L ∈ C.reverse.layers, ∀ a ∈ L.gates, t ∉ a.wireSet := by
    intro L hL a ha
    rcases List.mem_map.mp hL with ⟨L₀, hL₀, rfl⟩
    exact htw L₀ (List.mem_reverse.mp hL₀) a (List.mem_reverse.mp ha)
  rw [run_append, run_append, hMid, run_update_of_not_mem C.reverse htw_rev, run_reverse_run]

/-- Uncompute-sandwich helper: if `C` never touches `g.target`, then `C ; g ; C.reverse`
only modifies `g.target` by whatever `g` does on `C.run s`. -/
theorem run_sandwich_single {n : ℕ} (C : ClassicalCircuit n) (g : ClassicalGate n)
    (_ht : ∀ L ∈ C.layers, ∀ a ∈ L.gates, a.target ≠ g.target)
    (htw : ∀ L ∈ C.layers, ∀ a ∈ L.gates, g.target ∉ a.wireSet)
    (s : Fin n → Bool) :
    ((C.append (ClassicalCircuit.single g)).append C.reverse).run s =
      Function.update s g.target (g.step (C.run s) g.target) := by
  apply run_sandwich_update C (ClassicalCircuit.single g) htw s
  rw [run_single]
  ext q
  by_cases hq : q = g.target
  · subst hq; simp
  · rw [g.step_of_ne_target _ hq, Function.update_of_ne hq]

/-- Embed a classical circuit along an injective wire map `f : Fin m → Fin n`. -/
def mapWires {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f) (C : ClassicalCircuit m) :
    ClassicalCircuit n :=
  ⟨C.layers.map (ClassicalLayer.mapWires f hf)⟩

@[simp] theorem depth_mapWires {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (C : ClassicalCircuit m) : (C.mapWires f hf).depth = C.depth := by
  simp [mapWires, depth]

@[simp] theorem size_mapWires {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (C : ClassicalCircuit m) : (C.mapWires f hf).size = C.size := by
  have aux : ∀ ls : List (ClassicalLayer m),
      ((ls.map (ClassicalLayer.mapWires f hf)).flatMap ClassicalLayer.gates).length =
        (ls.flatMap ClassicalLayer.gates).length := by
    intro ls
    induction ls with
    | nil => simp
    | cons L ls ih => simp [ClassicalLayer.mapWires, ih]
  exact aux C.layers

theorem run_mapWires_apply {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (C : ClassicalCircuit m) (s : Fin n → Bool) (q : Fin m) :
    (C.mapWires f hf).run s (f q) = C.run (s ∘ f) q := by
  have aux : ∀ (ls : List (ClassicalLayer m)) (st : Fin n → Bool),
      (ls.map (ClassicalLayer.mapWires f hf)).foldl (fun x L => L.run x) st ∘ f =
        ls.foldl (fun x L => L.run x) (st ∘ f) := by
    intro ls
    induction ls with
    | nil => intro st; rfl
    | cons L ls ih =>
      intro st
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih]
      congr 1
      ext u
      exact L.run_mapWires_apply f hf st u
  exact congrFun (aux C.layers s) q

theorem run_mapWires_of_not_range {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (C : ClassicalCircuit m) (s : Fin n → Bool) {q : Fin n} (hq : ∀ i, f i ≠ q) :
    (C.mapWires f hf).run s q = s q := by
  apply run_of_not_target
  intro L hL g hg
  rcases List.mem_map.mp hL with ⟨L₀, _, rfl⟩
  rcases List.mem_map.mp hg with ⟨g₀, _, rfl⟩
  rw [ClassicalGate.target_mapWires]
  exact hq g₀.target

theorem wireSet_mapWires_mem {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (C : ClassicalCircuit m) {L : ClassicalLayer n} (hL : L ∈ (C.mapWires f hf).layers)
    {g : ClassicalGate n} (hg : g ∈ L.gates) {q : Fin n} (hq : q ∈ g.wireSet) :
    ∃ i : Fin m, f i = q := by
  rcases List.mem_map.mp hL with ⟨L₀, _, rfl⟩
  rcases List.mem_map.mp hg with ⟨g₀, _, rfl⟩
  rw [ClassicalGate.wireSet_mapWires] at hq
  rcases Finset.mem_image.mp hq with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

/-- Merge two wire-disjoint classical layers into one parallel layer. -/
def mergeLayer {n : ℕ} (L₁ L₂ : ClassicalLayer n)
    (h : ∀ g₁ ∈ L₁.gates, ∀ g₂ ∈ L₂.gates, Disjoint g₁.wireSet g₂.wireSet) :
    ClassicalLayer n :=
  ⟨L₁.gates ++ L₂.gates, List.pairwise_append.mpr ⟨L₁.disjoint, L₂.disjoint, h⟩⟩

theorem run_mergeLayer {n : ℕ} (L₁ L₂ : ClassicalLayer n)
    (h : ∀ g₁ ∈ L₁.gates, ∀ g₂ ∈ L₂.gates, Disjoint g₁.wireSet g₂.wireSet)
    (s : Fin n → Bool) :
    (mergeLayer L₁ L₂ h).run s = L₂.run (L₁.run s) :=
  List.foldl_append

theorem run_comm_layer_of_disjoint {n : ℕ} (L₁ L₂ : ClassicalLayer n)
    (h : ∀ g₁ ∈ L₁.gates, ∀ g₂ ∈ L₂.gates, Disjoint g₁.wireSet g₂.wireSet)
    (s : Fin n → Bool) :
    L₁.run (L₂.run s) = L₂.run (L₁.run s) := by
  have hgate_layer : ∀ (g : ClassicalGate n) (gs : List (ClassicalGate n)),
      (∀ g' ∈ gs, Disjoint g.wireSet g'.wireSet) → ∀ st,
      gs.foldl (fun x a => a.step x) (g.step st) =
        g.step (gs.foldl (fun x a => a.step x) st) := by
    intro g gs
    induction gs with
    | nil => intro _ _; rfl
    | cons a gs ih =>
      intro hdisj st
      rw [List.foldl_cons, List.foldl_cons,
        ClassicalGate.step_comm_of_disjoint (hdisj a (List.mem_cons_self ..)).symm,
        ih (fun a' ha' => hdisj a' (List.mem_cons_of_mem a ha'))]
  have aux : ∀ (gs₁ gs₂ : List (ClassicalGate n)),
      (∀ g₁ ∈ gs₁, ∀ g₂ ∈ gs₂, Disjoint g₁.wireSet g₂.wireSet) → ∀ st,
      gs₁.foldl (fun x a => a.step x) (gs₂.foldl (fun x b => b.step x) st) =
        gs₂.foldl (fun x b => b.step x) (gs₁.foldl (fun x a => a.step x) st) := by
    intro gs₁
    induction gs₁ with
    | nil => intro _ _ _; rfl
    | cons g₁ gs₁ ih =>
      intro gs₂ hdisj st
      rw [List.foldl_cons, List.foldl_cons,
        ← hgate_layer g₁ gs₂ (hdisj g₁ (List.mem_cons_self ..)),
        ih gs₂ (fun a ha b hb => hdisj a (List.mem_cons_of_mem g₁ ha) b hb)]
  exact aux L₁.gates L₂.gates h s

private def zipLayers {n : ℕ} :
    (ls₁ ls₂ : List (ClassicalLayer n)) →
    (∀ L₁ ∈ ls₁, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ ls₂, ∀ g₂ ∈ L₂.gates, Disjoint g₁.wireSet g₂.wireSet) →
    List (ClassicalLayer n)
  | [], ls₂, _ => ls₂
  | ls₁, [], _ => ls₁
  | L₁ :: ls₁, L₂ :: ls₂, h =>
    mergeLayer L₁ L₂ (h L₁ (List.mem_cons_self ..) · · L₂ (List.mem_cons_self ..)) ::
      zipLayers ls₁ ls₂ (fun A hA g₁ hg₁ B hB g₂ hg₂ =>
        h A (List.mem_cons_of_mem L₁ hA) g₁ hg₁ B (List.mem_cons_of_mem L₂ hB) g₂ hg₂)

/-- Parallel composition of two wire-disjoint classical circuits. -/
def parallel {n : ℕ} (C₁ C₂ : ClassicalCircuit n)
    (h : ∀ L₁ ∈ C₁.layers, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ C₂.layers, ∀ g₂ ∈ L₂.gates,
      Disjoint g₁.wireSet g₂.wireSet) : ClassicalCircuit n :=
  ⟨zipLayers C₁.layers C₂.layers h⟩

theorem depth_parallel {n : ℕ} (C₁ C₂ : ClassicalCircuit n)
    (h : ∀ L₁ ∈ C₁.layers, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ C₂.layers, ∀ g₂ ∈ L₂.gates,
      Disjoint g₁.wireSet g₂.wireSet) :
    (C₁.parallel C₂ h).depth = max C₁.depth C₂.depth := by
  have aux : ∀ (ls₁ ls₂ : List (ClassicalLayer n))
      (hd : ∀ L₁ ∈ ls₁, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ ls₂, ∀ g₂ ∈ L₂.gates,
        Disjoint g₁.wireSet g₂.wireSet),
      (zipLayers ls₁ ls₂ hd).length = max ls₁.length ls₂.length := by
    intro ls₁
    induction ls₁ with
    | nil => intro ls₂ _; simp [zipLayers]
    | cons L₁ ls₁ ih =>
      intro ls₂ hd
      cases ls₂ with
      | nil => simp [zipLayers]
      | cons L₂ ls₂ =>
        simp only [zipLayers, List.length_cons, ih]
        omega
  exact aux C₁.layers C₂.layers h

theorem size_parallel {n : ℕ} (C₁ C₂ : ClassicalCircuit n)
    (h : ∀ L₁ ∈ C₁.layers, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ C₂.layers, ∀ g₂ ∈ L₂.gates,
      Disjoint g₁.wireSet g₂.wireSet) :
    (C₁.parallel C₂ h).size = C₁.size + C₂.size := by
  have aux : ∀ (ls₁ ls₂ : List (ClassicalLayer n))
      (hd : ∀ L₁ ∈ ls₁, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ ls₂, ∀ g₂ ∈ L₂.gates,
        Disjoint g₁.wireSet g₂.wireSet),
      ((zipLayers ls₁ ls₂ hd).flatMap ClassicalLayer.gates).length =
        (ls₁.flatMap ClassicalLayer.gates).length + (ls₂.flatMap ClassicalLayer.gates).length := by
    intro ls₁
    induction ls₁ with
    | nil => intro ls₂ _; simp [zipLayers]
    | cons L₁ ls₁ ih =>
      intro ls₂ hd
      cases ls₂ with
      | nil => simp [zipLayers]
      | cons L₂ ls₂ =>
        simp only [zipLayers, List.flatMap_cons, List.length_append, mergeLayer, ih]
        omega
  exact aux C₁.layers C₂.layers h

theorem run_parallel {n : ℕ} (C₁ C₂ : ClassicalCircuit n)
    (h : ∀ L₁ ∈ C₁.layers, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ C₂.layers, ∀ g₂ ∈ L₂.gates,
      Disjoint g₁.wireSet g₂.wireSet)
    (s : Fin n → Bool) :
    (C₁.parallel C₂ h).run s = C₂.run (C₁.run s) := by
  have hcomm_list : ∀ (L : ClassicalLayer n) (ls : List (ClassicalLayer n)),
      (∀ g₁ ∈ L.gates, ∀ L₂ ∈ ls, ∀ g₂ ∈ L₂.gates, Disjoint g₁.wireSet g₂.wireSet) →
      ∀ st, ls.foldl (fun x A => A.run x) (L.run st) =
        L.run (ls.foldl (fun x A => A.run x) st) := by
    intro L ls
    induction ls with
    | nil => intro _ _; rfl
    | cons A ls ih =>
      intro hd st
      rw [List.foldl_cons, List.foldl_cons,
        run_comm_layer_of_disjoint A L (fun g₁ hg₁ g₂ hg₂ =>
          (hd g₂ hg₂ A (List.mem_cons_self ..) g₁ hg₁).symm),
        ih (fun g₁ hg₁ B hB g₂ hg₂ => hd g₁ hg₁ B (List.mem_cons_of_mem A hB) g₂ hg₂)]
  have aux : ∀ (ls₁ ls₂ : List (ClassicalLayer n))
      (hd : ∀ L₁ ∈ ls₁, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ ls₂, ∀ g₂ ∈ L₂.gates,
        Disjoint g₁.wireSet g₂.wireSet) (st : Fin n → Bool),
      (zipLayers ls₁ ls₂ hd).foldl (fun x L => L.run x) st =
        ls₂.foldl (fun x L => L.run x) (ls₁.foldl (fun x L => L.run x) st) := by
    intro ls₁
    induction ls₁ with
    | nil => intro ls₂ _ st; simp [zipLayers]
    | cons L₁ ls₁ ih =>
      intro ls₂ hd st
      cases ls₂ with
      | nil => simp [zipLayers]
      | cons L₂ ls₂ =>
        simp only [zipLayers, List.foldl_cons]
        rw [run_mergeLayer, ih]
        rw [hcomm_list L₂ ls₁ (fun g₂ hg₂ A hA g₁ hg₁ =>
          (hd A (List.mem_cons_of_mem L₁ hA) g₁ hg₁ L₂ (List.mem_cons_self ..) g₂ hg₂).symm)]
  exact aux C₁.layers C₂.layers h s

theorem wireSet_parallel_mem {n : ℕ} (C₁ C₂ : ClassicalCircuit n)
    (h : ∀ L₁ ∈ C₁.layers, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ C₂.layers, ∀ g₂ ∈ L₂.gates,
      Disjoint g₁.wireSet g₂.wireSet)
    {L : ClassicalLayer n} (hL : L ∈ (C₁.parallel C₂ h).layers)
    {g : ClassicalGate n} (hg : g ∈ L.gates) :
    (∃ L₁ ∈ C₁.layers, g ∈ L₁.gates) ∨ (∃ L₂ ∈ C₂.layers, g ∈ L₂.gates) := by
  have aux : ∀ (ls₁ ls₂ : List (ClassicalLayer n))
      (hd : ∀ L₁ ∈ ls₁, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ ls₂, ∀ g₂ ∈ L₂.gates,
        Disjoint g₁.wireSet g₂.wireSet)
      (A : ClassicalLayer n) (hA : A ∈ zipLayers ls₁ ls₂ hd) (a : ClassicalGate n)
      (ha : a ∈ A.gates),
      (∃ L₁ ∈ ls₁, a ∈ L₁.gates) ∨ (∃ L₂ ∈ ls₂, a ∈ L₂.gates) := by
    intro ls₁
    induction ls₁ with
    | nil => intro ls₂ _ A hA a ha; exact Or.inr ⟨A, hA, ha⟩
    | cons L₁ ls₁ ih =>
      intro ls₂ hd A hA a ha
      cases ls₂ with
      | nil => exact Or.inl ⟨A, hA, ha⟩
      | cons L₂ ls₂ =>
        simp only [zipLayers, List.mem_cons] at hA
        rcases hA with rfl | htail
        · simp only [mergeLayer, List.mem_append] at ha
          rcases ha with ha1 | ha2
          · exact Or.inl ⟨L₁, List.mem_cons_self .., ha1⟩
          · exact Or.inr ⟨L₂, List.mem_cons_self .., ha2⟩
        · rcases ih ls₂ _ A htail a ha with ⟨B, hB, hab⟩ | ⟨B, hB, hab⟩
          · exact Or.inl ⟨B, List.mem_cons_of_mem L₁ hB, hab⟩
          · exact Or.inr ⟨B, List.mem_cons_of_mem L₂ hB, hab⟩
  exact aux C₁.layers C₂.layers h L hL g hg

end ClassicalCircuit

/-! ### Boolean conjunction helper -/

/-- Boolean conjunction of all wire values in `qs`. -/
def allTrue {n : ℕ} (qs : List (Fin n)) (s : Fin n → Bool) : Bool :=
  qs.all s

@[simp] theorem allTrue_nil {n : ℕ} (s : Fin n → Bool) : allTrue [] s = true := by rfl

@[simp] theorem allTrue_cons {n : ℕ} (q : Fin n) (qs : List (Fin n)) (s : Fin n → Bool) :
    allTrue (q :: qs) s = (s q && allTrue qs s) := by rfl

@[simp] theorem allTrue_append {n : ℕ} (qs₁ qs₂ : List (Fin n)) (s : Fin n → Bool) :
    allTrue (qs₁ ++ qs₂) s = (allTrue qs₁ s && allTrue qs₂ s) :=
  List.all_append

theorem allTrue_eq_true_iff {n : ℕ} (qs : List (Fin n)) (s : Fin n → Bool) :
    allTrue qs s = true ↔ ∀ q ∈ qs, s q = true :=
  List.all_eq_true

theorem allTrue_congr {n : ℕ} {qs : List (Fin n)} {s₁ s₂ : Fin n → Bool}
    (h : ∀ q ∈ qs, s₁ q = s₂ q) : allTrue qs s₁ = allTrue qs s₂ := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [allTrue_cons, allTrue_cons, h q (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem q hx))]

/-! ### Barenco Lemma 7.2: linear-depth dirty-ancilla `MCX` -/

/-- Auxiliary toggle circuit for Barenco Lemma 7.2: given `cs` (`≥ 2` controls) and `ws`
(`cs.length - 1` dirty ancillae), toggles `ws.head` by `allTrue cs s` without modifying `cs`
or any wire outside `ws`, in depth and size `2 * cs.length - 3`. -/
private def toggleTop {n : ℕ} : List (Fin n) → List (Fin n) → ClassicalCircuit n
  | [c₁, c₂], [w₀] =>
    if h : c₁ ≠ c₂ ∧ c₁ ≠ w₀ ∧ c₂ ≠ w₀ then
      ClassicalCircuit.single (.toffoli c₁ c₂ w₀ h.1 h.2.1 h.2.2)
    else ClassicalCircuit.empty n
  | c₁ :: c₂ :: c₃ :: cs, w₀ :: w₁ :: ws =>
    if h : c₁ ≠ w₁ ∧ c₁ ≠ w₀ ∧ w₁ ≠ w₀ then
      let g := ClassicalCircuit.single (.toffoli c₁ w₁ w₀ h.1 h.2.1 h.2.2)
      let sub := toggleTop (c₂ :: c₃ :: cs) (w₁ :: ws)
      (g.append sub).append g
    else ClassicalCircuit.empty n
  | _, _ => ClassicalCircuit.empty n

private theorem toggleTop_spec {n : ℕ} (cs ws : List (Fin n)) (hnd : (cs ++ ws).Nodup)
    (hge : 2 ≤ cs.length) (hlen : cs.length = ws.length + 1) :
    let C := toggleTop cs ws
    C.depth = 2 * cs.length - 3 ∧
    C.size = 2 * cs.length - 3 ∧
    (∀ L ∈ C.layers, ∀ g ∈ L.gates, g.target ∈ ws) ∧
    (∀ L ∈ C.layers, ∀ g ∈ L.gates, ∀ q ∈ g.wireSet, q ∈ cs ∨ q ∈ ws) ∧
    (∀ (w₀ : Fin n), ws.head? = some w₀ → ∀ s : Fin n → Bool,
      C.run s w₀ = (s w₀ ^^ allTrue cs s)) := by
  induction cs generalizing ws with
  | nil => simp at hge
  | cons c₁ cs₁ ih =>
    cases cs₁ with
    | nil => simp at hge
    | cons c₂ cs₂ =>
      cases cs₂ with
      | nil =>
        cases ws with
        | nil => simp at hlen
        | cons w₀ ws' =>
          cases ws' with
          | nil =>
            have h12 : c₁ ≠ c₂ := by intro h; subst h; simp at hnd
            have h1w : c₁ ≠ w₀ := by intro h; subst h; simp at hnd
            have h2w : c₂ ≠ w₀ := by intro h; subst h; simp at hnd
            have hcond : c₁ ≠ c₂ ∧ c₁ ≠ w₀ ∧ c₂ ≠ w₀ := ⟨h12, h1w, h2w⟩
            have heq : toggleTop [c₁, c₂] [w₀] =
                ClassicalCircuit.single (.toffoli c₁ c₂ w₀ h12 h1w h2w) := by
              simp [toggleTop, hcond]
            refine ⟨by rw [heq]; simp, by rw [heq]; simp, ?_, ?_, ?_⟩
            · intro L hL g hg
              rw [heq] at hL
              simp only [ClassicalCircuit.single, ClassicalCircuit.ofLayer, ClassicalLayer.single,
                List.mem_singleton] at hL
              subst hL
              simp only [List.mem_singleton] at hg
              subst hg; simp [ClassicalGate.target]
            · intro L hL g hg q hq
              rw [heq] at hL
              simp only [ClassicalCircuit.single, ClassicalCircuit.ofLayer, ClassicalLayer.single,
                List.mem_singleton] at hL
              subst hL
              simp only [List.mem_singleton] at hg
              subst hg
              simp only [ClassicalGate.wireSet, Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl | rfl <;> simp
            · intro w hw s
              simp only [List.head?_cons, Option.some.injEq] at hw; subst hw
              rw [heq]
              simp [ClassicalGate.step, allTrue]
          | cons _ _ => simp at hlen
      | cons c₃ cs =>
        cases ws with
        | nil => simp at hlen
        | cons w₀ ws₁ =>
          cases ws₁ with
          | nil => simp at hlen
          | cons w₁ ws' =>
            have h1w1 : c₁ ≠ w₁ := by intro h; subst h; simp at hnd
            have h1w0 : c₁ ≠ w₀ := by intro h; subst h; simp at hnd
            have hw10 : w₁ ≠ w₀ := by
              intro h; subst h
              have hws_nd : (w₁ :: w₁ :: ws').Nodup :=
                hnd.sublist (List.sublist_append_right _ _)
              simp at hws_nd
            have hcond : c₁ ≠ w₁ ∧ c₁ ≠ w₀ ∧ w₁ ≠ w₀ := ⟨h1w1, h1w0, hw10⟩
            have hsub_nd : ((c₂ :: c₃ :: cs) ++ (w₁ :: ws')).Nodup :=
              hnd.sublist ((List.Sublist.cons c₁ (List.Sublist.refl _)).append
                (List.Sublist.cons w₀ (List.Sublist.refl _)))
            have hsub_ge : 2 ≤ (c₂ :: c₃ :: cs).length := by simp
            have hsub_len : (c₂ :: c₃ :: cs).length = (w₁ :: ws').length + 1 := by
              simp at hlen ⊢; omega
            rcases ih (w₁ :: ws') hsub_nd hsub_ge hsub_len with ⟨hd, hs, htarg, hwires, hrun⟩
            set g := ClassicalGate.toffoli c₁ w₁ w₀ h1w1 h1w0 hw10
            set sub := toggleTop (c₂ :: c₃ :: cs) (w₁ :: ws')
            have heq : toggleTop (c₁ :: c₂ :: c₃ :: cs) (w₀ :: w₁ :: ws') =
                ((ClassicalCircuit.single g).append sub).append (ClassicalCircuit.single g) := by
              simp [toggleTop, hcond, g, sub]
            have hc1_not_w : c₁ ∉ w₁ :: ws' := by
              intro hm
              rw [List.cons_append, List.nodup_cons] at hnd
              exact hnd.1 (List.mem_cons_of_mem c₂ (List.mem_cons_of_mem c₃
                (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem w₀ hm)))))
            have hw0_not_w : w₀ ∉ w₁ :: ws' := by
              intro hm
              have hws_nd : (w₀ :: w₁ :: ws').Nodup :=
                hnd.sublist (List.sublist_append_right _ _)
              exact (List.nodup_cons.mp hws_nd).1 hm
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [heq]; simp only [ClassicalCircuit.depth_append, ClassicalCircuit.depth_single, hd]
              simp only [List.length_cons]; omega
            · rw [heq]; simp only [ClassicalCircuit.size_append, ClassicalCircuit.size_single, hs]
              simp only [List.length_cons]; omega
            · intro L hL a ha
              rw [heq] at hL
              simp only [ClassicalCircuit.append, ClassicalCircuit.single,
                ClassicalCircuit.ofLayer, ClassicalLayer.single, List.mem_append,
                List.mem_singleton] at hL
              rcases hL with (rfl | hsubL) | rfl
              · simp only [List.mem_singleton] at ha; subst ha; simp [g, ClassicalGate.target]
              · exact List.mem_cons_of_mem w₀ (htarg L hsubL a ha)
              · simp only [List.mem_singleton] at ha; subst ha; simp [g, ClassicalGate.target]
            · intro L hL a ha q hq
              rw [heq] at hL
              simp only [ClassicalCircuit.append, ClassicalCircuit.single,
                ClassicalCircuit.ofLayer, ClassicalLayer.single, List.mem_append,
                List.mem_singleton] at hL
              rcases hL with (rfl | hsubL) | rfl
              · simp only [List.mem_singleton] at ha; subst ha
                simp only [g, ClassicalGate.wireSet, Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl <;> simp
              · rcases hwires L hsubL a ha q hq with h1 | h2
                · exact Or.inl (List.mem_cons_of_mem c₁ h1)
                · exact Or.inr (List.mem_cons_of_mem w₀ h2)
              · simp only [List.mem_singleton] at ha; subst ha
                simp only [g, ClassicalGate.wireSet, Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl <;> simp
            · intro w hw s
              simp only [List.head?_cons, Option.some.injEq] at hw; subst hw
              rw [heq]
              simp only [ClassicalCircuit.run_append, ClassicalCircuit.run_single]
              set s₁ := g.step s
              have hs1_w0 : s₁ w₀ = (s w₀ ^^ (s c₁ && s w₁)) := by simp [s₁, g]
              have hs1_c1 : s₁ c₁ = s c₁ := by simp [s₁, g, h1w0]
              have hs1_w1 : s₁ w₁ = s w₁ := by simp [s₁, g, hw10]
              have hs1_cs : allTrue (c₂ :: c₃ :: cs) s₁ = allTrue (c₂ :: c₃ :: cs) s := by
                have hnotw0 : w₀ ∉ c₂ :: c₃ :: cs := by
                  intro hm
                  rw [List.nodup_append] at hnd
                  exact hnd.2.2 w₀ (List.mem_cons_of_mem c₁ hm) w₀ (List.mem_cons_self ..) rfl
                apply allTrue_congr
                intro c hc
                have hcw0 : c ≠ w₀ := fun h => hnotw0 (h ▸ hc)
                simp [s₁, g, hcw0]
              have hsub_w0 : sub.run s₁ w₀ = s₁ w₀ :=
                sub.run_of_not_target s₁ (fun L hL a ha heq' => hw0_not_w (heq' ▸ htarg L hL a ha))
              have hsub_c1 : sub.run s₁ c₁ = s₁ c₁ :=
                sub.run_of_not_target s₁ (fun L hL a ha heq' => hc1_not_w (heq' ▸ htarg L hL a ha))
              have hsub_w1 : sub.run s₁ w₁ = (s₁ w₁ ^^ allTrue (c₂ :: c₃ :: cs) s₁) :=
                hrun w₁ rfl s₁
              have hgstep : ∀ st : Fin n → Bool, g.step st w₀ = (st w₀ ^^ (st c₁ && st w₁)) :=
                fun _ => by simp [g, ClassicalGate.step]
              rw [hgstep, hsub_w0, hsub_c1, hsub_w1, hs1_w0, hs1_c1, hs1_w1, hs1_cs,
                allTrue_cons c₁ (c₂ :: c₃ :: cs) s]
              cases s w₀ <;> cases s c₁ <;> cases s w₁ <;> cases allTrue (c₂ :: c₃ :: cs) s <;>
                rfl

/-- Barenco Lemma 7.2 dirty-ancilla `MCX` on controls `cs`, dirty ancillae `ws`, and target `t`
(requiring `cs.length ≤ ws.length + 2` and pairwise distinct wires for correctness), with depth
and size `≤ 4 * cs.length + 1`. -/
def mcxDirty {n : ℕ} (cs ws : List (Fin n)) (t : Fin n) : ClassicalCircuit n :=
  match cs with
  | [] => ClassicalCircuit.single (.x t)
  | [c] =>
    if h : c ≠ t then ClassicalCircuit.single (.cnot c t h) else ClassicalCircuit.empty n
  | [c₁, c₂] =>
    if h : c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t then
      ClassicalCircuit.single (.toffoli c₁ c₂ t h.1 h.2.1 h.2.2)
    else ClassicalCircuit.empty n
  | c₀ :: c₁ :: c₂ :: rest =>
    let k := (c₁ :: c₂ :: rest).length - 1
    let ws' := ws.take k
    match ws' with
    | [] => ClassicalCircuit.empty n
    | w₀ :: wsRest =>
      if h : c₀ ≠ w₀ ∧ c₀ ≠ t ∧ w₀ ≠ t then
        let g := ClassicalCircuit.single (.toffoli c₀ w₀ t h.1 h.2.1 h.2.2)
        let U := toggleTop (c₁ :: c₂ :: rest) (w₀ :: wsRest)
        ((g.append U).append g).append U.reverse
      else ClassicalCircuit.empty n

/-- Correctness, linear depth, and linear size of Barenco Lemma 7.2 (`mcxDirty`). -/
theorem mcxDirty_spec {n : ℕ} (cs ws : List (Fin n)) (t : Fin n)
    (hnd : (cs ++ ws ++ [t]).Nodup) (hlen : cs.length ≤ ws.length + 2) :
    let C := mcxDirty cs ws t
    C.depth ≤ 4 * cs.length + 1 ∧
    C.size ≤ 4 * cs.length + 1 ∧
    ∀ s : Fin n → Bool, C.run s = Function.update s t (s t ^^ allTrue cs s) := by
  cases cs with
  | nil =>
    refine ⟨by simp [mcxDirty], by simp [mcxDirty], fun s => ?_⟩
    simp [mcxDirty, ClassicalGate.step]
  | cons c₀ cs₁ =>
    cases cs₁ with
    | nil =>
      have hct : c₀ ≠ t := by intro h; subst h; simp at hnd
      have heq : mcxDirty [c₀] ws t = ClassicalCircuit.single (.cnot c₀ t hct) := by
        simp [mcxDirty, hct]
      refine ⟨by rw [heq]; simp, by rw [heq]; simp, fun s => ?_⟩
      rw [heq]; simp [ClassicalGate.step, allTrue]
    | cons c₁ cs₂ =>
      cases cs₂ with
      | nil =>
        have h12 : c₀ ≠ c₁ := by intro h; subst h; simp at hnd
        have h1t : c₀ ≠ t := by intro h; subst h; simp at hnd
        have h2t : c₁ ≠ t := by intro h; subst h; simp at hnd
        have hcond : c₀ ≠ c₁ ∧ c₀ ≠ t ∧ c₁ ≠ t := ⟨h12, h1t, h2t⟩
        have heq : mcxDirty [c₀, c₁] ws t =
            ClassicalCircuit.single (.toffoli c₀ c₁ t h12 h1t h2t) := by
          simp [mcxDirty, hcond]
        refine ⟨by rw [heq]; simp, by rw [heq]; simp, fun s => ?_⟩
        rw [heq]; simp [ClassicalGate.step, allTrue]
      | cons c₂ rest =>
        set k := (c₁ :: c₂ :: rest).length - 1
        set ws' := ws.take k
        have hwk : ws'.length = k := by
          simp only [ws', List.length_take, k]
          simp only [List.length_cons] at hlen ⊢
          omega
        cases hws' : ws' with
        | nil => rw [hws'] at hwk; simp [k] at hwk
        | cons w₀ wsRest =>
          have hsub_nd : ((c₁ :: c₂ :: rest) ++ (w₀ :: wsRest)).Nodup := by
            rw [← hws']
            exact hnd.sublist (((List.Sublist.cons c₀ (List.Sublist.refl _)).append
              (List.take_sublist k ws)).trans (List.sublist_append_left _ [t]))
          have hsub_ge : 2 ≤ (c₁ :: c₂ :: rest).length := by simp
          have hsub_len : (c₁ :: c₂ :: rest).length = (w₀ :: wsRest).length + 1 := by
            rw [← hws', hwk]; simp [k]
          have hw₀_mem : w₀ ∈ ws :=
            List.take_subset k ws (by change w₀ ∈ ws'; rw [hws']; exact List.mem_cons_self ..)
          have h0w : c₀ ≠ w₀ := by
            intro h; subst h
            rw [List.append_assoc, List.cons_append, List.nodup_cons] at hnd
            exact hnd.1 (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hw₀_mem))))
          have h0t : c₀ ≠ t := by intro h; subst h; simp at hnd
          have hwt : w₀ ≠ t := by
            intro h; subst h
            rw [List.append_assoc, List.nodup_append] at hnd
            have h2 := hnd.2.1
            rw [List.nodup_append] at h2
            exact h2.2.2 w₀ hw₀_mem w₀ (List.mem_singleton.mpr rfl) rfl
          have hcond : c₀ ≠ w₀ ∧ c₀ ≠ t ∧ w₀ ≠ t := ⟨h0w, h0t, hwt⟩
          set g := ClassicalGate.toffoli c₀ w₀ t h0w h0t hwt
          set U := toggleTop (c₁ :: c₂ :: rest) (w₀ :: wsRest)
          have heq : mcxDirty (c₀ :: c₁ :: c₂ :: rest) ws t =
              (((ClassicalCircuit.single g).append U).append (ClassicalCircuit.single g)).append
                U.reverse := by
            change (match ws' with
              | [] => ClassicalCircuit.empty n
              | w₀ :: wsRest =>
                if h : c₀ ≠ w₀ ∧ c₀ ≠ t ∧ w₀ ≠ t then
                  let g := ClassicalCircuit.single (.toffoli c₀ w₀ t h.1 h.2.1 h.2.2)
                  let U := toggleTop (c₁ :: c₂ :: rest) (w₀ :: wsRest)
                  ((g.append U).append g).append U.reverse
                else ClassicalCircuit.empty n) = _
            rw [hws']
            simp [hcond, g, U]
          have hU := toggleTop_spec (c₁ :: c₂ :: rest) (w₀ :: wsRest) hsub_nd hsub_ge hsub_len
          change U.depth = _ ∧ U.size = _ ∧ _ ∧ _ ∧ _ at hU
          rcases hU with ⟨hdU, hsU, htargU, hwiresU, hrunU⟩
          refine ⟨?_, ?_, ?_⟩
          · rw [heq]
            simp only [ClassicalCircuit.depth_append, ClassicalCircuit.depth_single,
              ClassicalCircuit.depth_reverse, hdU]
            simp only [List.length_cons]
            omega
          · rw [heq]
            simp only [ClassicalCircuit.size_append, ClassicalCircuit.size_single,
              ClassicalCircuit.size_reverse, hsU]
            simp only [List.length_cons]
            omega
          · intro s
            rw [heq]
            have ht_not_U : ∀ L ∈ U.layers, ∀ a ∈ L.gates, t ∉ a.wireSet := by
              intro L hL a ha htm
              rcases hwiresU L hL a ha t htm with htc | htw
              · rw [List.nodup_append] at hnd
                exact hnd.2.2 t (List.mem_append.mpr (Or.inl (List.mem_cons_of_mem c₀ htc))) t
                  (List.mem_singleton.mpr rfl) rfl
              · rw [List.nodup_append] at hnd
                have htw' : t ∈ ws :=
                  List.take_subset k ws (by change t ∈ ws'; rw [hws']; exact htw)
                exact hnd.2.2 t (List.mem_append.mpr (Or.inr htw')) t
                  (List.mem_singleton.mpr rfl) rfl
            have ht_not_targ : ∀ L ∈ U.layers, ∀ a ∈ L.gates, a.target ≠ t := fun L hL a ha heq' =>
              ht_not_U L hL a ha (heq' ▸ a.target_mem_wireSet)
            have hsnd := ClassicalCircuit.run_sandwich_single U g ht_not_targ ht_not_U (g.step s)
            have heq_run :
                ((((ClassicalCircuit.single g).append U).append (ClassicalCircuit.single g)).append
                    U.reverse).run s =
                  ((U.append (ClassicalCircuit.single g)).append U.reverse).run (g.step s) := by
              simp [ClassicalCircuit.run_append]
            rw [heq_run, hsnd]
            have hU_c0 : U.run (g.step s) c₀ = s c₀ := by
              have hc0_not_ws : c₀ ∉ w₀ :: wsRest := by
                intro hm
                rw [List.append_assoc, List.cons_append, List.nodup_cons] at hnd
                have hm' : c₀ ∈ ws :=
                  List.take_subset k ws (by change c₀ ∈ ws'; rw [hws']; exact hm)
                exact hnd.1 (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hm'))))
              rw [U.run_of_not_target (q := c₀) _
                (fun L hL a ha heq' => hc0_not_ws (heq' ▸ htargU L hL a ha))]
              simp [g, ClassicalGate.step, h0t]
            have hU_t : U.run (g.step s) t = g.step s t :=
              U.run_of_not_target _ ht_not_targ
            have hU_w0 : U.run (g.step s) w₀ = (s w₀ ^^ allTrue (c₁ :: c₂ :: rest) s) := by
              rw [hrunU w₀ rfl (g.step s)]
              have hgw0 : g.step s w₀ = s w₀ := by simp [g, ClassicalGate.step, hwt]
              have hgcs : allTrue (c₁ :: c₂ :: rest) (g.step s) = allTrue (c₁ :: c₂ :: rest) s := by
                apply allTrue_congr
                intro c hc
                have hct : c ≠ t := by
                  intro h; subst h
                  rw [List.nodup_append] at hnd
                  exact hnd.2.2 c (List.mem_append.mpr (Or.inl (List.mem_cons_of_mem c₀ hc))) c
                    (List.mem_singleton.mpr rfl) rfl
                simp [g, ClassicalGate.step, hct]
              rw [hgw0, hgcs]
            ext q
            by_cases hqt : q = t
            · subst hqt
              have hgstep : ∀ st : Fin n → Bool, g.step st q = (st q ^^ (st c₀ && st w₀)) :=
                fun _ => by simp [g, ClassicalGate.step]
              simp only [g, ClassicalGate.target, Function.update_self]
              change g.step (U.run (g.step s)) q = _
              rw [hgstep, hU_t, hU_c0, hU_w0, hgstep, allTrue_cons c₀ (c₁ :: c₂ :: rest) s]
              cases s q <;> cases s c₀ <;> cases s w₀ <;> cases allTrue (c₁ :: c₂ :: rest) s <;> rfl
            · simp only [g, ClassicalGate.target, Function.update_of_ne hqt, ClassicalGate.step]

end Papers.arxiv_2603_16527
