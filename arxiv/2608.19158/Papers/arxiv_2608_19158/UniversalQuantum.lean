module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import Papers.arxiv_2608_19158.ComplexityClasses

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Data.List.GetD

/-!
# Universal Layered Quantum Circuit Primitives

This module builds the core exact quantum circuit primitives over the standard
`Cslib.Quantum.GateCode` gate set (`{H, NOT, CNOT, Toffoli}`), used to construct the universal
layered quantum simulator (`UniversalSimulator.lean`) and polylog-depth amplification / oracle
subcircuits under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* wire-disjoint gate and layer commutativity (`placedGate_matrix_comm_of_disjoint`,
  `circuit_matrix_comm_of_disjoint`, `ofCodes_transpose_eq_flatMap`),
* exact single-qubit Hadamard semantics (`eval_hadamardCode_apply`),
* polynomial-time capped powers of two (`cappedPow2`),
* parallel controlled-swap (`cswapLayers`, `classicalRun_parallelCswap`) and `3 * h`-depth
  binary-tree `CSWAP` routing (`routeTreeLayers`, `readBit_classicalRun_routeTree_active`,
  `classicalRun_routeTree_inactive`),
* constant-depth (`depth = 12`) fresh-ancilla `CSWAP`-Hadamard gate execution gadget
  (`execSlotLayers`, `eval_execSlotLayers`).

## Main definitions

* `Papers.arxiv_2608_19158.cappedPow2`, `cswapLayers`, `routeBit`, `routeTreeLevel`,
  `routeTreeLayers`, `execSlotLayers`.

## Main results

* `Papers.arxiv_2608_19158.ofCodes_transpose_eq_flatMap`: layer-by-layer parallel execution of
  pairwise wire-disjoint layered circuits equals sequential concatenation.
* `Papers.arxiv_2608_19158.readBit_classicalRun_routeTree_active`,
  `Papers.arxiv_2608_19158.classicalRun_routeTree_inactive`: exact `O(log W)`-depth routing.
* `Papers.arxiv_2608_19158.eval_execSlotLayers`: exact zero-error universal gate execution.
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Wire-Disjoint Gate Commutativity and Single-Hadamard Semantics -/

/-- Two placed gates on disjoint wire ranges commute. -/
theorem placedGate_matrix_comm_of_disjoint {m : ℕ} (g₁ g₂ : PlacedGate m)
    (hdisj : ∀ i j, g₁.wires i ≠ g₂.wires j) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, PlacedGate.matrix_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, ← ite_and]
  let z₁ : Fin m → Bool := fun j ↦ if ∃ i, g₁.wires i = j then x j else y j
  let z₂ : Fin m → Bool := fun j ↦ if ∃ i, g₂.wires i = j then x j else y j
  have h1 : ∀ z : Fin m → Bool,
      ((∀ j, (¬∃ i, g₂.wires i = j) → z j = x j) ∧
        ∀ j, (¬∃ i, g₁.wires i = j) → y j = z j) ↔
      (z = z₁ ∧ ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j) := by
    intro z
    constructor
    · rintro ⟨hzx, hyz⟩
      refine ⟨funext fun j ↦ ?_, fun j hj1 hj2 ↦ (hyz j hj1).trans (hzx j hj2)⟩
      dsimp only [z₁]
      by_cases hj1 : ∃ i, g₁.wires i = j
      · simp only [hj1, ↓reduceIte]
        obtain ⟨i, rfl⟩ := hj1
        exact hzx (g₁.wires i) fun ⟨i', hi'⟩ ↦ hdisj i i' hi'.symm
      · simp only [hj1, ↓reduceIte]
        exact (hyz j hj1).symm
    · rintro ⟨rfl, hyx⟩
      refine ⟨fun j hj2 ↦ ?_, fun j hj1 ↦ ?_⟩
      · dsimp only [z₁]
        by_cases hj1 : ∃ i, g₁.wires i = j
        · simp [hj1]
        · simp only [hj1, ↓reduceIte]; exact hyx j hj1 hj2
      · dsimp only [z₁]; simp [hj1]
  have h2 : ∀ z : Fin m → Bool,
      ((∀ j, (¬∃ i, g₁.wires i = j) → z j = x j) ∧
        ∀ j, (¬∃ i, g₂.wires i = j) → y j = z j) ↔
      (z = z₂ ∧ ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j) := by
    intro z
    constructor
    · rintro ⟨hzx, hyz⟩
      refine ⟨funext fun j ↦ ?_, fun j hj1 hj2 ↦ (hyz j hj2).trans (hzx j hj1)⟩
      dsimp only [z₂]
      by_cases hj2 : ∃ i, g₂.wires i = j
      · simp only [hj2, ↓reduceIte]
        obtain ⟨i, rfl⟩ := hj2
        exact hzx (g₂.wires i) fun ⟨i', hi'⟩ ↦ hdisj i' i hi'
      · simp only [hj2, ↓reduceIte]
        exact (hyz j hj2).symm
    · rintro ⟨rfl, hyx⟩
      refine ⟨fun j hj1 ↦ ?_, fun j hj2 ↦ ?_⟩
      · dsimp only [z₂]
        by_cases hj2 : ∃ i, g₂.wires i = j
        · simp [hj2]
        · simp only [hj2, ↓reduceIte]; exact hyx j hj1 hj2
      · dsimp only [z₂]; simp [hj2]
  have hL : ∑ z : Fin m → Bool,
        (if (∀ j, (¬∃ i, g₂.wires i = j) → z j = x j) ∧
            ∀ j, (¬∃ i, g₁.wires i = j) → y j = z j then
          (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (z ∘ g₁.wires) *
            (g₂.gate : Matrix _ _ ℂ) (z ∘ g₂.wires) (x ∘ g₂.wires) else 0) =
      ∑ z : Fin m → Bool,
        (if z = z₁ ∧ ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j then
          (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (z ∘ g₁.wires) *
            (g₂.gate : Matrix _ _ ℂ) (z ∘ g₂.wires) (x ∘ g₂.wires) else 0) :=
    Finset.sum_congr rfl fun z _ ↦ if_congr (h1 z) rfl rfl
  have hR : ∑ z : Fin m → Bool,
        (if (∀ j, (¬∃ i, g₁.wires i = j) → z j = x j) ∧
            ∀ j, (¬∃ i, g₂.wires i = j) → y j = z j then
          (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (z ∘ g₂.wires) *
            (g₁.gate : Matrix _ _ ℂ) (z ∘ g₁.wires) (x ∘ g₁.wires) else 0) =
      ∑ z : Fin m → Bool,
        (if z = z₂ ∧ ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j then
          (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (z ∘ g₂.wires) *
            (g₁.gate : Matrix _ _ ℂ) (z ∘ g₁.wires) (x ∘ g₁.wires) else 0) :=
    Finset.sum_congr rfl fun z _ ↦ if_congr (h2 z) rfl rfl
  rw [hL, hR]
  rw [Finset.sum_eq_single z₁ (fun z _ hz ↦ ite_eq_right fun hc ↦ hz hc.1)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single z₂ (fun z _ hz ↦ ite_eq_right fun hc ↦ hz hc.1)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases h : ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j
  · rw [ite_eq_left ⟨rfl, h⟩, ite_eq_left ⟨rfl, h⟩]
    have hz1g1 : z₁ ∘ g₁.wires = x ∘ g₁.wires := funext fun i ↦ by simp [z₁]
    have hz1g2 : z₁ ∘ g₂.wires = y ∘ g₂.wires := funext fun i ↦ by
      dsimp only [Function.comp_apply, z₁]
      have : ¬∃ i', g₁.wires i' = g₂.wires i := fun ⟨i', hi'⟩ ↦ hdisj i' i hi'
      simp [this]
    have hz2g2 : z₂ ∘ g₂.wires = x ∘ g₂.wires := funext fun i ↦ by simp [z₂]
    have hz2g1 : z₂ ∘ g₁.wires = y ∘ g₁.wires := funext fun i ↦ by
      dsimp only [Function.comp_apply, z₂]
      have : ¬∃ i', g₂.wires i' = g₁.wires i := fun ⟨i', hi'⟩ ↦ hdisj i i' hi'.symm
      simp [this]
    rw [hz1g1, hz1g2, hz2g2, hz2g1, mul_comm]
  · rw [ite_eq_right (fun hc ↦ h hc.2), ite_eq_right (fun hc ↦ h hc.2)]

/-- Two circuits on disjoint wire sets commute. -/
theorem circuit_matrix_comm_of_disjoint {m : ℕ} (C₁ C₂ : Circuit m)
    (hdisj : ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ i j, g₁.wires i ≠ g₂.wires j) :
    C₁.matrix * C₂.matrix = C₂.matrix * C₁.matrix := by
  induction C₁ with
  | nil => simp
  | cons g₁ C₁ ih =>
    simp only [Circuit.matrix_cons]
    have hg₁ : g₁.matrix * C₂.matrix = C₂.matrix * g₁.matrix := by
      clear ih
      induction C₂ with
      | nil => simp
      | cons g₂ C₂ ih₂ =>
        simp only [Circuit.matrix_cons]
        rw [← mul_assoc,
          ih₂ (fun g₁' hg₁' g₂' hg₂' ↦ hdisj g₁' hg₁' g₂' (List.mem_cons_of_mem _ hg₂')),
          mul_assoc,
          placedGate_matrix_comm_of_disjoint g₁ g₂
            (hdisj g₁ (List.mem_cons_self ..) g₂ (List.mem_cons_self ..)),
          ← mul_assoc]
    rw [mul_assoc, hg₁, ← mul_assoc,
      ih (fun g₁' hg₁' g₂' hg₂' ↦ hdisj g₁' (List.mem_cons_of_mem _ hg₁') g₂' hg₂'), mul_assoc]

/-- The wires touched by `toPlacedGate? m g` are contained in `gateCodeWires g`. -/
lemma mem_gateCodeWires_of_toPlacedGate? {m : ℕ} {g : GateCode} {pg : PlacedGate m}
    (hpg : g.toPlacedGate? m = some pg) (i : Fin pg.arity) :
    (pg.wires i).val ∈ gateCodeWires g := by
  match g with
  | (true, t, []) =>
    simp only [GateCode.toPlacedGate?] at hpg
    split_ifs at hpg with ht
    · cases hpg; fin_cases i; simp [gateCodeWires_eq]; rfl
  | (true, t, _ :: _) => simp [GateCode.toPlacedGate?] at hpg
  | (false, t, []) =>
    simp only [GateCode.toPlacedGate?] at hpg
    split_ifs at hpg with ht
    · cases hpg; fin_cases i; simp [gateCodeWires_eq]; rfl
  | (false, t, [c]) =>
    simp only [GateCode.toPlacedGate?] at hpg
    split_ifs at hpg with h
    · cases hpg; fin_cases i <;> simp [gateCodeWires_eq]
  | (false, t, [c₁, c₂]) =>
    simp only [GateCode.toPlacedGate?] at hpg
    split_ifs at hpg with h
    · cases hpg; fin_cases i <;> simp [gateCodeWires_eq]
  | (false, t, _ :: _ :: _ :: _) => simp [GateCode.toPlacedGate?] at hpg

/-- Two gate-code lists acting on disjoint wire sets commute under `Circuit.ofCodes`. -/
theorem ofCodes_comm_of_disjoint {m : ℕ} (gs₁ gs₂ : List GateCode)
    (hdisj : ∀ g₁ ∈ gs₁, ∀ g₂ ∈ gs₂, ∀ w ∈ gateCodeWires g₁, w ∉ gateCodeWires g₂) :
    (Circuit.ofCodes m (gs₁ ++ gs₂)).matrix = (Circuit.ofCodes m (gs₂ ++ gs₁)).matrix := by
  rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.matrix_append, Circuit.matrix_append]
  refine circuit_matrix_comm_of_disjoint _ _ fun pg₂ hpg₂ pg₁ hpg₁ i j heq ↦ ?_
  simp only [Circuit.ofCodes, List.mem_filterMap] at hpg₁ hpg₂
  obtain ⟨g₁, hg₁, hto₁⟩ := hpg₁
  obtain ⟨g₂, hg₂, hto₂⟩ := hpg₂
  have hw₁ := mem_gateCodeWires_of_toPlacedGate? hto₁ j
  have hw₂ := mem_gateCodeWires_of_toPlacedGate? hto₂ i
  rw [heq] at hw₂
  exact hdisj g₁ hg₁ g₂ hg₂ _ hw₁ hw₂

/-- Parallel layer-by-layer execution of a list of pairwise wire-disjoint layered circuits equals
concatenating them sequentially. -/
theorem ofCodes_transpose_eq_flatMap {m : ℕ} (D : ℕ) (blocks : List (List (List GateCode)))
    (hlen : ∀ B ∈ blocks, B.length = D)
    (hdisj : blocks.Pairwise fun B₁ B₂ ↦
      ∀ l₁ ∈ B₁, ∀ g₁ ∈ l₁, ∀ l₂ ∈ B₂, ∀ g₂ ∈ l₂,
        ∀ w ∈ gateCodeWires g₁, w ∉ gateCodeWires g₂) :
    (Circuit.ofCodes m (((List.range D).map fun r ↦
        blocks.flatMap fun B ↦ B.getD r []).flatten)).matrix =
      (Circuit.ofCodes m (blocks.flatMap List.flatten)).matrix := by
  induction blocks generalizing D with
  | nil => simp
  | cons B Bs ih =>
    obtain ⟨hB_Bs, hBs_pw⟩ := List.pairwise_cons.mp hdisj
    have hB_len : B.length = D := hlen B (List.mem_cons_self ..)
    have hBs_len : ∀ B' ∈ Bs, B'.length = D := fun B' hB' ↦ hlen B' (List.mem_cons_of_mem _ hB')
    -- Separate `B` from `Bs` layer by layer by commuting `B`'s layers past `Bs`'s earlier layers.
    have hstep : ∀ k ≤ D,
        (Circuit.ofCodes m (((List.range k).map fun r ↦
            B.getD r [] ++ Bs.flatMap fun B' ↦ B'.getD r []).flatten)).matrix =
          (Circuit.ofCodes m
            (((List.range k).map fun r ↦ B.getD r []).flatten ++
              ((List.range k).map fun r ↦ Bs.flatMap fun B' ↦ B'.getD r []).flatten)).matrix := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ihk =>
        simp only [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_cons, List.flatten_nil, List.append_nil]
        rw [Circuit.ofCodes_append, Circuit.matrix_append, ihk (by omega),
          ← Circuit.matrix_append, ← Circuit.ofCodes_append,
          List.append_assoc, List.append_assoc]
        have hcomm : (Circuit.ofCodes m
              (((List.range k).map fun r ↦ Bs.flatMap fun B' ↦ B'.getD r []).flatten ++
                B.getD k [])).matrix =
            (Circuit.ofCodes m
              (B.getD k [] ++
                ((List.range k).map fun r ↦ Bs.flatMap fun B' ↦ B'.getD r []).flatten)).matrix := by
          refine ofCodes_comm_of_disjoint _ _ fun g₁ hg₁ g₂ hg₂ w hw₁ hw₂ ↦ ?_
          rw [List.mem_flatten] at hg₁
          obtain ⟨l, hl, hg₁⟩ := hg₁
          rw [List.mem_map] at hl
          obtain ⟨r, hr, rfl⟩ := hl
          rw [List.mem_flatMap] at hg₁
          obtain ⟨B', hB', hg₁⟩ := hg₁
          have hr_lt : r < B'.length := by
            rw [hBs_len B' hB']; exact lt_trans (List.mem_range.mp hr) hk
          have hk_lt : k < B.length := by rw [hB_len]; exact hk
          rw [List.getD_eq_getElem _ _ hr_lt] at hg₁
          rw [List.getD_eq_getElem _ _ hk_lt] at hg₂
          exact hB_Bs B' hB' _ (List.getElem_mem hk_lt) g₂ hg₂ _ (List.getElem_mem hr_lt) g₁ hg₁ w
            hw₂ hw₁
        rw [Circuit.ofCodes_append, Circuit.matrix_append,
          ← List.append_assoc (((List.range k).map _).flatten) (B.getD k []),
          Circuit.ofCodes_append, Circuit.matrix_append, hcomm,
          Circuit.ofCodes_append, Circuit.matrix_append, ← mul_assoc, ← Circuit.matrix_append,
          ← Circuit.ofCodes_append, ← List.append_assoc]
        simp only [Circuit.ofCodes_append, Circuit.matrix_append, mul_assoc]
    have hB_rec : ((List.range D).map fun r ↦ B.getD r []).flatten = B.flatten := by
      congr 1
      apply List.ext_getElem (by simp [hB_len])
      intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi₂, Option.getD_some]
    have hcons : ((List.range D).map fun r ↦ (B :: Bs).flatMap fun B' ↦ B'.getD r []).flatten =
        ((List.range D).map fun r ↦ B.getD r [] ++ Bs.flatMap fun B' ↦ B'.getD r []).flatten := by
      simp [List.flatMap_cons]
    rw [hcons, hstep D le_rfl, hB_rec, Circuit.ofCodes_append, Circuit.matrix_append,
      ih D hBs_len hBs_pw, ← Circuit.matrix_append, ← Circuit.ofCodes_append, List.flatMap_cons]

/-- Action of a single Hadamard gate `(true, q, [])` on an arbitrary state `ψ : Qubits m`. -/
lemma eval_hadamardCode_apply {m q : ℕ} (hq : q < m) (ψ : Qubits m) (y : Fin m → Bool) :
    (Circuit.eval (Circuit.ofCodes m [(true, q, [])]) ψ).ofLp y =
      ((Real.sqrt 2)⁻¹ : ℝ) *
        (ψ.ofLp (Function.update y ⟨q, hq⟩ false) +
          (if y ⟨q, hq⟩ then (-1 : ℂ) else 1) * ψ.ofLp (Function.update y ⟨q, hq⟩ true)) := by
  let emb : Fin 1 ↪ Fin m := ⟨![⟨q, hq⟩], fun i j _ ↦ Subsingleton.elim i j⟩
  have hcode : Circuit.ofCodes m [(true, q, [])] = [⟨1, Gate.hadamard, emb⟩] := by
    simp [Circuit.ofCodes, GateCode.toPlacedGate?, hq, emb]
  rw [hcode, Circuit.eval_cons, Circuit.eval_nil]
  change (∑ z : Fin m → Bool,
    (PlacedGate.mk 1 Gate.hadamard emb).matrix.val y z * ψ.ofLp z) = _
  simp only [PlacedGate.matrix_apply, ite_mul, zero_mul]
  let z₀ := Function.update y ⟨q, hq⟩ false
  let z₁ := Function.update y ⟨q, hq⟩ true
  have hne : z₀ ≠ z₁ := fun h ↦ by
    have := congrFun h ⟨q, hq⟩; simp [z₀, z₁] at this
  have hcond : ∀ z : Fin m → Bool,
      (∀ j : Fin m, (¬∃ i : Fin 1, emb i = j) → y j = z j) ↔ z = z₀ ∨ z = z₁ := by
    intro z
    constructor
    · intro h
      cases hz : z ⟨q, hq⟩ with
      | false =>
        left; funext j
        by_cases hj : j = ⟨q, hq⟩
        · subst hj; simp [z₀, hz]
        · dsimp only [z₀]; rw [Function.update_of_ne hj]
          exact (h j fun ⟨i, hi⟩ ↦ hj (by fin_cases i; exact hi.symm)).symm
      | true =>
        right; funext j
        by_cases hj : j = ⟨q, hq⟩
        · subst hj; simp [z₁, hz]
        · dsimp only [z₁]; rw [Function.update_of_ne hj]
          exact (h j fun ⟨i, hi⟩ ↦ hj (by fin_cases i; exact hi.symm)).symm
    · rintro (rfl | rfl) j hj
      · have hjne : j ≠ ⟨q, hq⟩ := fun h ↦ hj ⟨0, h.symm⟩
        simp [z₀, hjne]
      · have hjne : j ≠ ⟨q, hq⟩ := fun h ↦ hj ⟨0, h.symm⟩
        simp [z₁, hjne]
  have hsupp : ∑ z : Fin m → Bool,
        (if ∀ j : Fin m, (¬∃ i : Fin 1, emb i = j) → y j = z j then
          (Gate.hadamard : Matrix _ _ ℂ) (y ∘ emb) (z ∘ emb) * ψ.ofLp z else 0) =
      (Gate.hadamard : Matrix _ _ ℂ) (y ∘ emb) (z₀ ∘ emb) * ψ.ofLp z₀ +
        (Gate.hadamard : Matrix _ _ ℂ) (y ∘ emb) (z₁ ∘ emb) * ψ.ofLp z₁ := by
    rw [← Finset.sum_subset (s₁ := {z₀, z₁}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
      simp only [hcond, true_or, or_true, ↓reduceIte]
    · intro z _ hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      exact ite_eq_right fun h ↦ by rcases (hcond z).mp h with rfl | rfl <;> simp at hz
  rw [hsupp, Gate.hadamard_apply, Gate.hadamard_apply]
  have hz0e : (z₀ ∘ emb) 0 = false := by
    change Function.update y ⟨q, hq⟩ false ⟨q, hq⟩ = false; simp
  have hz1e : (z₁ ∘ emb) 0 = true := by
    change Function.update y ⟨q, hq⟩ true ⟨q, hq⟩ = true; simp
  have hye : (y ∘ emb) 0 = y ⟨q, hq⟩ := rfl
  rw [hz0e, hz1e, hye]
  cases y ⟨q, hq⟩ <;> simp <;> ring

/-! ### Part 2: Capped Powers of Two in Polynomial Time & Binary-Tree `CSWAP` Router -/

/-- `min B (2 ^ p)`, computable in polynomial time in unary `(B, p)`. -/
def cappedPow2 (B p : ℕ) : ℕ := min B (2 ^ p)

lemma cappedPow2_eq (B p : ℕ) : cappedPow2 B p = min B (2 ^ p) := by
  unfold cappedPow2; rfl

@[fun_prop]
theorem computableInPolyTime_cappedPow2 :
    ComputableInPolyTime (fun x : ℕ × ℕ ↦ cappedPow2 x.1 x.2)
      (encPair encUnary encUnary) encUnary := by
  let step : ℕ × ℕ → ℕ × ℕ := fun st ↦ (st.1, min st.1 (st.2 + st.2))
  obtain ⟨heff, hspec⟩ := ComputableInPolyTime.iterate_spec
    (count := fun x : ℕ × ℕ ↦ x.2)
    (init := fun x : ℕ × ℕ ↦ (x.1, min x.1 1))
    (step := step)
    (encIn := encPair encUnary encUnary)
    (encState := encPair encUnary encUnary)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun x i st ↦ st.1 = x.1 ∧ st.2 = min x.1 (2 ^ i))
    (fun x ↦ ⟨rfl, by simp⟩)
    (fun x i st _ ⟨h1, h2⟩ ↦ by
      refine ⟨h1, ?_⟩
      dsimp only [step]
      rw [h1, h2, pow_succ, mul_two]
      omega)
    (size := fun x ↦ 4 * x.1 + 4)
    (ComputableInPolyTime.polyBounded (by fun_prop))
    (fun x i st _ ⟨h1, h2⟩ ↦ by
      have hf : ∀ w : List Bool, (frame w).length ≤ 2 * w.length + 2 := fun w ↦ by
        induction w with
        | nil => simp [frame]
        | cons b ws ih => simp [frame]; omega
      change (frame (encUnary st.1) ++ encUnary st.2).length ≤ 4 * x.1 + 4
      rw [List.length_append]
      have h1len : (encUnary st.1).length = st.1 := by simp [encUnary_apply]
      have h2len : (encUnary st.2).length = st.2 := by simp [encUnary_apply]
      have hfr := hf (encUnary st.1)
      omega)
  convert heff.snd' using 1
  funext x
  exact (hspec x).2.symm

/-- Three-layer controlled-swap `CSWAP(c, u, v)` over `{CNOT, Toffoli}` (`depth = 3`). -/
def cswapLayers (c u v : ℕ) : List (List GateCode) :=
  [[(false, u, [v])], [(false, v, [c, u])], [(false, u, [v])]]

lemma cswapLayers_eq (c u v : ℕ) :
    cswapLayers c u v = [[(false, u, [v])], [(false, v, [c, u])], [(false, u, [v])]] := by
  unfold cswapLayers; rfl

@[fun_prop]
theorem computableInPolyTime_cswapLayers {α : Type} {enc : α ↪ List Bool} {c u v : α → ℕ}
    (hc : ComputableInPolyTime c enc encUnary) (hu : ComputableInPolyTime u enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun a ↦ cswapLayers (c a) (u a) (v a)) enc
      (encList (encList encGateCode)) := by
  unfold cswapLayers
  have g1 : ComputableInPolyTime (fun a ↦ [(false, u a, [v a])]) enc
      (encList encGateCode) := by fun_prop
  have g2 : ComputableInPolyTime (fun a ↦ [(false, v a, [c a, u a])]) enc
      (encList encGateCode) := by fun_prop
  exact ComputableInPolyTime.cons' g1
    (ComputableInPolyTime.cons' g2 (ComputableInPolyTime.cons' g1 (ComputableInPolyTime.const [])))

lemma isClassical_cswapLayers {m c u v : ℕ} (hc : c < m) (hu : u < m) (hv : v < m)
    (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v) :
    GateCode.IsClassical m (cswapLayers c u v).flatten := by
  intro g hg
  simp only [cswapLayers, List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨rfl, by simp [GateCode.WellFormed, huv, hu, hv]⟩
  · exact ⟨rfl, by simp [GateCode.WellFormed, hcu, huv.symm, hcv.symm, hc, hu, hv]⟩
  · exact ⟨rfl, by simp [GateCode.WellFormed, huv, hu, hv]⟩

lemma readBit_classicalRun_cswap {m c u v : ℕ} (_hc : c < m) (hu : u < m) (hv : v < m)
    (hcu : c ≠ u) (_hcv : c ≠ v) (huv : u ≠ v) (x : Fin m → Bool) (q : ℕ) :
    readBit (GateCode.classicalRun (cswapLayers c u v).flatten x) q =
      if readBit x c then
        (if q = u then readBit x v else if q = v then readBit x u else readBit x q)
      else readBit x q := by
  simp only [cswapLayers, List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append,
    List.nil_append, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
    GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
    List.all_cons, List.all_nil, Bool.and_true, hu, hv, and_true]
  by_cases hqu : q = u
  · subst hqu
    cases readBit x c <;> cases readBit x q <;> cases readBit x v <;>
      simp [huv, huv.symm, hcu]
  · by_cases hqv : q = v
    · subst hqv
      cases readBit x c <;> cases readBit x u <;> cases readBit x q <;>
        simp [huv.symm, hcu]
    · cases readBit x c <;> simp [hqu, hqv]

/-- Precomputed classical routing bit at tree level `r < h` and node `j < 2^r` for routing from
leaf `0` to target leaf `k < 2^h`. -/
def routeBit (h k r j : ℕ) : Bool :=
  decide (k / 2 ^ (h - r) = j) && decide (k / 2 ^ (h - 1 - r) % 2 = 1)

lemma routeBit_eq (h k r j : ℕ) :
    routeBit h k r j = (decide (k / 2 ^ (h - r) = j) && decide (k / 2 ^ (h - 1 - r) % 2 = 1)) := by
  unfold routeBit; rfl

/-- One level `r < h` (3 parallel layers) of the binary-tree `CSWAP` router on `2^h` leaves
`leafBase + t * step` (`t < 2^h`) with internal-node control wires starting at `ctrlBase`. -/
def routeTreeLevel (h leafBase step ctrlBase r : ℕ) : List (List GateCode) :=
  let s := 2 ^ (h - 1 - r)
  let nodes := List.range (2 ^ r)
  [ nodes.map fun j ↦
      (false, leafBase + j * (2 * s) * step, [leafBase + (j * (2 * s) + s) * step]),
    nodes.map fun j ↦
      (false, leafBase + (j * (2 * s) + s) * step,
        [ctrlBase + (2 ^ r - 1 + j), leafBase + j * (2 * s) * step]),
    nodes.map fun j ↦
      (false, leafBase + j * (2 * s) * step, [leafBase + (j * (2 * s) + s) * step]) ]

lemma routeTreeLevel_eq (h leafBase step ctrlBase r : ℕ) :
    routeTreeLevel h leafBase step ctrlBase r =
      let s := 2 ^ (h - 1 - r)
      let nodes := List.range (2 ^ r)
      [ nodes.map fun j ↦
          (false, leafBase + j * (2 * s) * step, [leafBase + (j * (2 * s) + s) * step]),
        nodes.map fun j ↦
          (false, leafBase + (j * (2 * s) + s) * step,
            [ctrlBase + (2 ^ r - 1 + j), leafBase + j * (2 * s) * step]),
        nodes.map fun j ↦
          (false, leafBase + j * (2 * s) * step, [leafBase + (j * (2 * s) + s) * step]) ] := by
  unfold routeTreeLevel; rfl

/-- Complete `3 * h`-layer binary-tree `CSWAP` router. -/
def routeTreeLayers (h leafBase step ctrlBase : ℕ) : List (List GateCode) :=
  (List.range h).flatMap (routeTreeLevel h leafBase step ctrlBase)

lemma routeTreeLayers_eq (h leafBase step ctrlBase : ℕ) :
    routeTreeLayers h leafBase step ctrlBase =
      (List.range h).flatMap (routeTreeLevel h leafBase step ctrlBase) := by
  unfold routeTreeLayers; rfl

lemma length_routeTreeLayers (h leafBase step ctrlBase : ℕ) :
    (routeTreeLayers h leafBase step ctrlBase).length = 3 * h := by
  simp only [routeTreeLayers, List.length_flatMap, routeTreeLevel, List.length_cons,
    List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  ring

/-- A single parallel level of disjoint `CSWAP`s acts identically to applying each `CSWAP`
sequentially. -/
lemma classicalRun_parallelCswap {m : ℕ} (triples : List (ℕ × ℕ × ℕ))
    (hvalid : ∀ t ∈ triples, t.1 < m ∧ t.2.1 < m ∧ t.2.2 < m ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (hdisj : triples.Pairwise fun t₁ t₂ ↦
      t₁.1 ≠ t₂.1 ∧ t₁.2.1 ≠ t₂.1 ∧ t₁.2.1 ≠ t₂.2.1 ∧ t₁.2.1 ≠ t₂.2.2 ∧
      t₁.2.2 ≠ t₂.1 ∧ t₁.2.2 ≠ t₂.2.1 ∧ t₁.2.2 ≠ t₂.2.2 ∧
      t₂.2.1 ≠ t₁.1 ∧ t₂.2.2 ≠ t₁.1)
    (x : Fin m → Bool) :
    GateCode.classicalRun
        ((triples.map fun t ↦ (false, t.2.1, [t.2.2])) ++
          (triples.map fun t ↦ (false, t.2.2, [t.1, t.2.1])) ++
          (triples.map fun t ↦ (false, t.2.1, [t.2.2]))) x =
      triples.foldl (fun y t ↦ GateCode.classicalRun (cswapLayers t.1 t.2.1 t.2.2).flatten y)
        x := by
  have hcl : GateCode.IsClassical m
      ((triples.map fun t ↦ (false, t.2.1, [t.2.2])) ++
        (triples.map fun t ↦ (false, t.2.2, [t.1, t.2.1])) ++
        (triples.map fun t ↦ (false, t.2.1, [t.2.2]))) := by
    intro g hg
    simp only [List.mem_append, List.mem_map] at hg
    rcases hg with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · obtain ⟨_, hu, hv, _, _, huv⟩ := hvalid t ht
      exact ⟨rfl, by simp [GateCode.WellFormed, hu, hv, huv]⟩
    · obtain ⟨hc, hu, hv, hcu, hcv, huv⟩ := hvalid t ht
      exact ⟨rfl, by simp [GateCode.WellFormed, hc, hu, hv, hcu, huv.symm, hcv.symm]⟩
    · obtain ⟨_, hu, hv, _, _, huv⟩ := hvalid t ht
      exact ⟨rfl, by simp [GateCode.WellFormed, hu, hv, huv]⟩
  have hcl_seq : GateCode.IsClassical m
      (triples.flatMap fun t ↦ (cswapLayers t.1 t.2.1 t.2.2).flatten) :=
    GateCode.IsClassical.flatMap fun t ht ↦ by
      obtain ⟨hc, hu, hv, hcu, hcv, huv⟩ := hvalid t ht
      exact isClassical_cswapLayers hc hu hv hcu hcv huv
  have hmat : (Circuit.ofCodes m
        ((triples.map fun t ↦ (false, t.2.1, [t.2.2])) ++
          (triples.map fun t ↦ (false, t.2.2, [t.1, t.2.1])) ++
          (triples.map fun t ↦ (false, t.2.1, [t.2.2])))).matrix =
      (Circuit.ofCodes m
        (triples.flatMap fun t ↦ (cswapLayers t.1 t.2.1 t.2.2).flatten)).matrix := by
    have htr := ofCodes_transpose_eq_flatMap (m := m) 3
      (triples.map fun t ↦ cswapLayers t.1 t.2.1 t.2.2)
      (fun B hB ↦ by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hB; rfl)
      (by
        rw [List.pairwise_map]
        refine hdisj.imp fun {t₁ t₂} hd l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂ ↦ ?_
        simp only [cswapLayers, List.mem_cons, List.not_mem_nil, or_false] at hl₁ hl₂
        rcases hl₁ with rfl | rfl | rfl <;> rcases hl₂ with rfl | rfl | rfl <;>
          simp only [List.mem_singleton] at hg₁ hg₂ <;> subst hg₁ hg₂ <;>
          simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂ <;>
          omega)
    have hlhs : ((List.range 3).map fun r ↦
          (triples.map fun t ↦ cswapLayers t.1 t.2.1 t.2.2).flatMap fun B ↦ B.getD r []).flatten =
        (triples.map fun t ↦ (false, t.2.1, [t.2.2])) ++
          (triples.map fun t ↦ (false, t.2.2, [t.1, t.2.1])) ++
          (triples.map fun t ↦ (false, t.2.1, [t.2.2])) := by
      have hfm : ∀ (l : List (ℕ × ℕ × ℕ)) (f : ℕ × ℕ × ℕ → GateCode),
          l.flatMap (fun a ↦ [f a]) = l.map f := fun l f ↦ by
        induction l with
        | nil => rfl
        | cons a l ih => simp [ih]
      simp only [show List.range 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.flatMap_map, cswapLayers,
        List.getD_cons_zero, List.getD_cons_succ, hfm, List.append_assoc]
    rw [hlhs, List.flatMap_map] at htr
    exact htr
  -- Convert matrix equality on `ket x` to `classicalRun` equality!
  let lhs := GateCode.classicalRun
    ((triples.map fun t ↦ (false, t.2.1, [t.2.2])) ++
      (triples.map fun t ↦ (false, t.2.2, [t.1, t.2.1])) ++
      (triples.map fun t ↦ (false, t.2.1, [t.2.2]))) x
  have hket : ket lhs =
      ket (GateCode.classicalRun
        (triples.flatMap fun t ↦ (cswapLayers t.1 t.2.1 t.2.2).flatten) x) := by
    rw [← Circuit.eval_ofCodes_ket hcl, ← Circuit.eval_ofCodes_ket hcl_seq, Circuit.eval,
      Circuit.eval, hmat]
  have heq : lhs =
      GateCode.classicalRun
        (triples.flatMap fun t ↦ (cswapLayers t.1 t.2.1 t.2.2).flatten) x := by
    by_contra hne
    have h0 := congrArg (fun ψ : Qubits m ↦ ψ.ofLp lhs) hket
    simp [ket_apply, hne] at h0
  change lhs = _
  rw [heq, GateCode.classicalRun_flatMap]

/-! ### Part 3: Exact Wire-Permutation Semantics of `routeTreeLayers` -/

/-- Exact action of `routeTreeLayers h leafBase step ctrlBase`:
- When `active = true` and control wires hold `routeBit h k r j` (for `k < 2^h`), and all leaves
  `leafBase + t * step` (`0 < t < 2^h`) start at `false`, it moves `leafBase` to
  `leafBase + k * step` (leaving all other leaves `false` and all non-leaf wires untouched).
- When `active = false` and all control wires are `false`, it is the identity on every wire. -/
lemma isClassical_routeTreeLayers {m h leafBase step ctrlBase : ℕ} (hstep : 0 < step)
    (hleaf : leafBase + 2 ^ h * step ≤ m)
    (hctrl : ctrlBase + 2 ^ h ≤ m)
    (hdisj : ∀ t < 2 ^ h, ∀ c < 2 ^ h - 1, leafBase + t * step ≠ ctrlBase + c) :
    GateCode.IsClassical m (routeTreeLayers h leafBase step ctrlBase).flatten := by
  intro g hg
  simp only [routeTreeLayers, List.mem_flatten, List.mem_flatMap, List.mem_range] at hg
  obtain ⟨layer, ⟨r, hr, hlayer⟩, hg⟩ := hg
  simp only [routeTreeLevel, List.mem_cons, List.not_mem_nil, or_false] at hlayer
  have hpow : 2 ^ r * (2 * 2 ^ (h - 1 - r)) = 2 ^ h := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rcases hlayer with rfl | rfl | rfl
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hjlt := List.mem_range.mp hj
    have hs : 0 < 2 ^ (h - 1 - r) := pow_pos (by norm_num) _
    have hu_idx : j * (2 * 2 ^ (h - 1 - r)) < 2 ^ h := by
      calc j * (2 * 2 ^ (h - 1 - r)) < (j + 1) * (2 * 2 ^ (h - 1 - r)) :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j) (by positivity)
        _ ≤ 2 ^ r * (2 * 2 ^ (h - 1 - r)) := Nat.mul_le_mul_right _ hjlt
        _ = 2 ^ h := hpow
    have hv_idx : j * (2 * 2 ^ (h - 1 - r)) + 2 ^ (h - 1 - r) < 2 ^ h := by
      have : j * (2 * 2 ^ (h - 1 - r)) + 2 ^ (h - 1 - r) < (j + 1) * (2 * 2 ^ (h - 1 - r)) := by
        rw [Nat.add_mul, one_mul]; omega
      calc _ < (j + 1) * (2 * 2 ^ (h - 1 - r)) := this
        _ ≤ 2 ^ r * (2 * 2 ^ (h - 1 - r)) := Nat.mul_le_mul_right _ hjlt
        _ = 2 ^ h := hpow
    have hu : leafBase + j * (2 * 2 ^ (h - 1 - r)) * step < m := by
      have := Nat.mul_le_mul_right step (Nat.succ_le_of_lt hu_idx)
      rw [Nat.succ_mul] at this; omega
    have hv : leafBase + (j * (2 * 2 ^ (h - 1 - r)) + 2 ^ (h - 1 - r)) * step < m := by
      have := Nat.mul_le_mul_right step (Nat.succ_le_of_lt hv_idx)
      rw [Nat.succ_mul] at this; omega
    have hne : leafBase + j * (2 * 2 ^ (h - 1 - r)) * step ≠
        leafBase + (j * (2 * 2 ^ (h - 1 - r)) + 2 ^ (h - 1 - r)) * step := by
      intro heq
      have := Nat.eq_of_mul_eq_mul_right hstep (Nat.add_left_cancel heq)
      omega
    exact ⟨rfl, by simp [GateCode.WellFormed, hu, hv, hstep.ne']⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hjlt := List.mem_range.mp hj
    have hs : 0 < 2 ^ (h - 1 - r) := pow_pos (by norm_num) _
    have hu_idx : j * (2 * 2 ^ (h - 1 - r)) < 2 ^ h := by
      calc j * (2 * 2 ^ (h - 1 - r)) < (j + 1) * (2 * 2 ^ (h - 1 - r)) :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j) (by positivity)
        _ ≤ 2 ^ r * (2 * 2 ^ (h - 1 - r)) := Nat.mul_le_mul_right _ hjlt
        _ = 2 ^ h := hpow
    have hv_idx : j * (2 * 2 ^ (h - 1 - r)) + 2 ^ (h - 1 - r) < 2 ^ h := by
      have : j * (2 * 2 ^ (h - 1 - r)) + 2 ^ (h - 1 - r) < (j + 1) * (2 * 2 ^ (h - 1 - r)) := by
        rw [Nat.add_mul, one_mul]; omega
      calc _ < (j + 1) * (2 * 2 ^ (h - 1 - r)) := this
        _ ≤ 2 ^ r * (2 * 2 ^ (h - 1 - r)) := Nat.mul_le_mul_right _ hjlt
        _ = 2 ^ h := hpow
    have hc_idx : 2 ^ r - 1 + j < 2 ^ h - 1 := by
      have hle : 2 ^ (r + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ, mul_two] at hle
      omega
    have hu : leafBase + j * (2 * 2 ^ (h - 1 - r)) * step < m := by
      have := Nat.mul_le_mul_right step (Nat.succ_le_of_lt hu_idx)
      rw [Nat.succ_mul] at this; omega
    have hv : leafBase + (j * (2 * 2 ^ (h - 1 - r)) + 2 ^ (h - 1 - r)) * step < m := by
      have := Nat.mul_le_mul_right step (Nat.succ_le_of_lt hv_idx)
      rw [Nat.succ_mul] at this; omega
    have hc : ctrlBase + (2 ^ r - 1 + j) < m := by omega
    have hcu := hdisj _ hu_idx _ hc_idx
    have hcv := hdisj _ hv_idx _ hc_idx
    exact ⟨rfl, by simp [GateCode.WellFormed, hc, hu, hv, hstep.ne', hcu.symm, hcv]⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hjlt := List.mem_range.mp hj
    have hs : 0 < 2 ^ (h - 1 - r) := pow_pos (by norm_num) _
    have hu_idx : j * (2 * 2 ^ (h - 1 - r)) < 2 ^ h := by
      calc j * (2 * 2 ^ (h - 1 - r)) < (j + 1) * (2 * 2 ^ (h - 1 - r)) :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j) (by positivity)
        _ ≤ 2 ^ r * (2 * 2 ^ (h - 1 - r)) := Nat.mul_le_mul_right _ hjlt
        _ = 2 ^ h := hpow
    have hv_idx : j * (2 * 2 ^ (h - 1 - r)) + 2 ^ (h - 1 - r) < 2 ^ h := by
      have : j * (2 * 2 ^ (h - 1 - r)) + 2 ^ (h - 1 - r) < (j + 1) * (2 * 2 ^ (h - 1 - r)) := by
        rw [Nat.add_mul, one_mul]; omega
      calc _ < (j + 1) * (2 * 2 ^ (h - 1 - r)) := this
        _ ≤ 2 ^ r * (2 * 2 ^ (h - 1 - r)) := Nat.mul_le_mul_right _ hjlt
        _ = 2 ^ h := hpow
    have hu : leafBase + j * (2 * 2 ^ (h - 1 - r)) * step < m := by
      have := Nat.mul_le_mul_right step (Nat.succ_le_of_lt hu_idx)
      rw [Nat.succ_mul] at this; omega
    have hv : leafBase + (j * (2 * 2 ^ (h - 1 - r)) + 2 ^ (h - 1 - r)) * step < m := by
      have := Nat.mul_le_mul_right step (Nat.succ_le_of_lt hv_idx)
      rw [Nat.succ_mul] at this; omega
    exact ⟨rfl, by simp [GateCode.WellFormed, hu, hv, hstep.ne']⟩

/-- If every control bit in `triples` is `false`, folding `cswapLayers` is the identity. -/
lemma foldl_cswap_all_false {m : ℕ} (triples : List (ℕ × ℕ × ℕ))
    (hvalid : ∀ t ∈ triples, t.1 < m ∧ t.2.1 < m ∧ t.2.2 < m ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (y : Fin m → Bool) (hfalse : ∀ t ∈ triples, readBit y t.1 = false) :
    triples.foldl (fun z t ↦ GateCode.classicalRun (cswapLayers t.1 t.2.1 t.2.2).flatten z) y =
      y := by
  induction triples with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldl_cons]
    obtain ⟨hc, hu, hv, hcu, hcv, huv⟩ := hvalid t (List.mem_cons_self ..)
    have hstep : GateCode.classicalRun (cswapLayers t.1 t.2.1 t.2.2).flatten y = y := by
      refine funext_readBit fun q ↦ ?_
      rw [readBit_classicalRun_cswap hc hu hv hcu hcv huv, hfalse t (List.mem_cons_self ..)]
      simp
    rw [hstep]
    exact ih (fun t' ht' ↦ hvalid t' (List.mem_cons_of_mem _ ht'))
      (fun t' ht' ↦ hfalse t' (List.mem_cons_of_mem _ ht'))

/-- If `triples` is pairwise disjoint and only the unique element `t₀` can have
`readBit y t₀.1 = true`, folding `cswapLayers` over `triples` equals applying `cswapLayers` to
`t₀` alone. -/
lemma foldl_cswap_single {m : ℕ} (triples : List (ℕ × ℕ × ℕ))
    (hvalid : ∀ t ∈ triples, t.1 < m ∧ t.2.1 < m ∧ t.2.2 < m ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (hdisj : triples.Pairwise fun t₁ t₂ ↦
      t₁.1 ≠ t₂.1 ∧ t₁.2.1 ≠ t₂.1 ∧ t₁.2.1 ≠ t₂.2.1 ∧ t₁.2.1 ≠ t₂.2.2 ∧
      t₁.2.2 ≠ t₂.1 ∧ t₁.2.2 ≠ t₂.2.1 ∧ t₁.2.2 ≠ t₂.2.2 ∧
      t₂.2.1 ≠ t₁.1 ∧ t₂.2.2 ≠ t₁.1)
    (y : Fin m → Bool) {t₀ : ℕ × ℕ × ℕ} (ht₀ : t₀ ∈ triples)
    (hother : ∀ t ∈ triples, t ≠ t₀ → readBit y t.1 = false) :
    triples.foldl (fun z t ↦ GateCode.classicalRun (cswapLayers t.1 t.2.1 t.2.2).flatten z) y =
      GateCode.classicalRun (cswapLayers t₀.1 t₀.2.1 t₀.2.2).flatten y := by
  induction triples generalizing y with
  | nil => simp at ht₀
  | cons t ts ih =>
    simp only [List.foldl_cons]
    obtain ⟨ht_ts, hts_pw⟩ := List.pairwise_cons.mp hdisj
    obtain ⟨hc, hu, hv, hcu, hcv, huv⟩ := hvalid t (List.mem_cons_self ..)
    rcases List.mem_cons.mp ht₀ with rfl | ht₀'
    · refine foldl_cswap_all_false ts (fun t' ht' ↦ hvalid t' (List.mem_cons_of_mem _ ht')) _ ?_
      intro t' ht'
      have hd := ht_ts t' ht'
      rw [readBit_classicalRun_cswap hc hu hv hcu hcv huv]
      have hne : t' ≠ t₀ := fun heq ↦ hd.1 (congrArg Prod.fst heq.symm)
      have hf := hother t' (List.mem_cons_of_mem _ ht') hne
      simp [hd.2.1.symm, hd.2.2.2.2.1.symm, hf]
    · have hd0 := ht_ts t₀ ht₀'
      have hne : t ≠ t₀ := fun heq ↦ hd0.1 (congrArg Prod.fst heq)
      have hstep : GateCode.classicalRun (cswapLayers t.1 t.2.1 t.2.2).flatten y = y := by
        refine funext_readBit fun q ↦ ?_
        rw [readBit_classicalRun_cswap hc hu hv hcu hcv huv, hother t (List.mem_cons_self ..) hne]
        simp
      rw [hstep]
      exact ih (fun t' ht' ↦ hvalid t' (List.mem_cons_of_mem _ ht')) hts_pw y ht₀'
        (fun t' ht' hne' ↦ hother t' (List.mem_cons_of_mem _ ht') hne')

/-- Helper: wire validity and pairwise disjointness for level `r < h` of `routeTreeLevel`. -/
private lemma routeTreeLevel_triples_spec {m h leafBase step ctrlBase r : ℕ}
    (hstep : 0 < step) (hr : r < h)
    (hleaf : leafBase + 2 ^ h * step ≤ m) (hctrl : ctrlBase + 2 ^ h ≤ m)
    (hdisj : ∀ t < 2 ^ h, ∀ c < 2 ^ h - 1, leafBase + t * step ≠ ctrlBase + c) :
    let s := 2 ^ (h - 1 - r)
    let triples : List (ℕ × ℕ × ℕ) := (List.range (2 ^ r)).map fun j ↦
      (ctrlBase + (2 ^ r - 1 + j),
        leafBase + j * (2 * s) * step,
        leafBase + (j * (2 * s) + s) * step)
    (∀ t ∈ triples, t.1 < m ∧ t.2.1 < m ∧ t.2.2 < m ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∧
    (triples.Pairwise fun t₁ t₂ ↦
      t₁.1 ≠ t₂.1 ∧ t₁.2.1 ≠ t₂.1 ∧ t₁.2.1 ≠ t₂.2.1 ∧ t₁.2.1 ≠ t₂.2.2 ∧
      t₁.2.2 ≠ t₂.1 ∧ t₁.2.2 ≠ t₂.2.1 ∧ t₁.2.2 ≠ t₂.2.2 ∧
      t₂.2.1 ≠ t₁.1 ∧ t₂.2.2 ≠ t₁.1) := by
  dsimp only
  set s := 2 ^ (h - 1 - r)
  have hpow : 2 ^ r * (2 * s) = 2 ^ h := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hs_pos : 0 < s := pow_pos (by norm_num) _
  have hidx_u : ∀ j < 2 ^ r, j * (2 * s) < 2 ^ h := fun j hj ↦ by
    calc j * (2 * s) < (j + 1) * (2 * s) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j) (by positivity)
      _ ≤ 2 ^ r * (2 * s) := Nat.mul_le_mul_right _ hj
      _ = 2 ^ h := hpow
  have hidx_v : ∀ j < 2 ^ r, j * (2 * s) + s < 2 ^ h := fun j hj ↦ by
    have : j * (2 * s) + s < (j + 1) * (2 * s) := by rw [Nat.add_mul, one_mul]; omega
    calc _ < (j + 1) * (2 * s) := this
      _ ≤ 2 ^ r * (2 * s) := Nat.mul_le_mul_right _ hj
      _ = 2 ^ h := hpow
  have hidx_c : ∀ j < 2 ^ r, 2 ^ r - 1 + j < 2 ^ h - 1 := fun j hj ↦ by
    have hle : 2 ^ (r + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ, mul_two] at hle; omega
  constructor
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    have hjlt := List.mem_range.mp hj
    have hu : leafBase + j * (2 * s) * step < m := by
      have := Nat.mul_le_mul_right step (Nat.succ_le_of_lt (hidx_u j hjlt))
      rw [Nat.succ_mul] at this; omega
    have hv : leafBase + (j * (2 * s) + s) * step < m := by
      have := Nat.mul_le_mul_right step (Nat.succ_le_of_lt (hidx_v j hjlt))
      rw [Nat.succ_mul] at this; omega
    have hc : ctrlBase + (2 ^ r - 1 + j) < m := by have := hidx_c j hjlt; omega
    have huv : leafBase + j * (2 * s) * step ≠ leafBase + (j * (2 * s) + s) * step := fun heq ↦ by
      have := Nat.eq_of_mul_eq_mul_right hstep (Nat.add_left_cancel heq); omega
    exact ⟨hc, hu, hv, (hdisj _ (hidx_u j hjlt) _ (hidx_c j hjlt)).symm,
      (hdisj _ (hidx_v j hjlt) _ (hidx_c j hjlt)).symm, huv⟩
  · rw [List.pairwise_iff_getElem]
    intro i₁ i₂ hi₁ hi₂ hlt
    simp only [List.length_map, List.length_range] at hi₁ hi₂
    simp only [List.getElem_map, List.getElem_range]
    have h12 : i₁ * (2 * s) + s < i₂ * (2 * s) := by
      have : (i₁ + 1) * (2 * s) ≤ i₂ * (2 * s) := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, one_mul] at this; omega
    have hneq : ∀ a b : ℕ, a < b → leafBase + a * step ≠ leafBase + b * step := fun a b hab heq ↦ by
      have := Nat.eq_of_mul_eq_mul_right hstep (Nat.add_left_cancel heq); omega
    exact ⟨by omega,
      hdisj _ (hidx_u i₁ hi₁) _ (hidx_c i₂ hi₂),
      hneq _ _ (by omega), hneq _ _ (by omega),
      hdisj _ (hidx_v i₁ hi₁) _ (hidx_c i₂ hi₂),
      hneq _ _ (by omega), hneq _ _ (by omega),
      hdisj _ (hidx_u i₂ hi₂) _ (hidx_c i₁ hi₁),
      hdisj _ (hidx_v i₂ hi₂) _ (hidx_c i₁ hi₁)⟩

/-- Exact wire-routing semantics of `routeTreeLayers` when active: if all control bits encode
`routeBit h k` for target `k < 2^h` and all non-zero leaves start at `false`, then
`routeTreeLayers` moves bit `leafBase` to `leafBase + k * step` (leaving all other leaves `false`
and all non-leaf wires unchanged). -/
lemma readBit_classicalRun_routeTree_active {m h leafBase step ctrlBase k : ℕ}
    (hstep : 0 < step) (hk : k < 2 ^ h)
    (hleaf : leafBase + 2 ^ h * step ≤ m) (hctrl : ctrlBase + 2 ^ h ≤ m)
    (hdisj : ∀ t < 2 ^ h, ∀ c < 2 ^ h - 1, leafBase + t * step ≠ ctrlBase + c)
    (x : Fin m → Bool)
    (hzeros : ∀ t, 0 < t → t < 2 ^ h → readBit x (leafBase + t * step) = false)
    (hbits : ∀ r < h, ∀ j < 2 ^ r,
      readBit x (ctrlBase + (2 ^ r - 1 + j)) = routeBit h k r j) (q : ℕ) :
    readBit (GateCode.classicalRun (routeTreeLayers h leafBase step ctrlBase).flatten x) q =
      if q = leafBase + k * step then readBit x leafBase
      else if ∃ t < 2 ^ h, q = leafBase + t * step then false
      else readBit x q := by
  have hinv : ∀ L ≤ h, ∀ q : ℕ,
      readBit (GateCode.classicalRun
        (((List.range L).flatMap (routeTreeLevel h leafBase step ctrlBase)).flatten) x) q =
        if q = leafBase + (k / 2 ^ (h - L)) * 2 ^ (h - L) * step then readBit x leafBase
        else if ∃ t < 2 ^ h, q = leafBase + t * step then false
        else readBit x q := by
    intro L hL
    induction L with
    | zero =>
      intro q
      simp only [List.range_zero, List.flatMap_nil, List.flatten_nil, GateCode.classicalRun_nil,
        Nat.sub_zero, Nat.div_eq_of_lt hk, zero_mul, add_zero]
      by_cases hq0 : q = leafBase
      · subst hq0; simp
      · simp only [hq0, ↓reduceIte]
        by_cases hqt : ∃ t < 2 ^ h, q = leafBase + t * step
        · obtain ⟨t, ht, rfl⟩ := hqt
          have htpos : 0 < t := by
            by_contra h0; push Not at h0
            have : t = 0 := by omega
            subst this; simp at hq0
          simp [hzeros t htpos ht]
        · simp [hqt]
    | succ r ihr =>
      intro q
      have hr : r < h := by omega
      set s := 2 ^ (h - 1 - r)
      have hs_pos : 0 < s := pow_pos (by norm_num) _
      have h2s : 2 ^ (h - r) = 2 * s := by
        rw [show h - r = (h - 1 - r) + 1 by omega, pow_succ']
      have hhr1 : h - (r + 1) = h - 1 - r := by omega
      set y := GateCode.classicalRun
        (((List.range r).flatMap (routeTreeLevel h leafBase step ctrlBase)).flatten) x
      have hy : ∀ q', readBit y q' =
          if q' = leafBase + (k / (2 * s)) * (2 * s) * step then readBit x leafBase
          else if ∃ t < 2 ^ h, q' = leafBase + t * step then false
          else readBit x q' := fun q' ↦ by
        simpa only [y, h2s] using ihr (by omega) q'
      let triples : List (ℕ × ℕ × ℕ) := (List.range (2 ^ r)).map fun j ↦
        (ctrlBase + (2 ^ r - 1 + j),
          leafBase + j * (2 * s) * step,
          leafBase + (j * (2 * s) + s) * step)
      obtain ⟨hvalid, hpw⟩ := routeTreeLevel_triples_spec hstep hr hleaf hctrl hdisj
      have hlvl : (routeTreeLevel h leafBase step ctrlBase r).flatten =
          (triples.map fun t ↦ (false, t.2.1, [t.2.2])) ++
            (triples.map fun t ↦ (false, t.2.2, [t.1, t.2.1])) ++
            (triples.map fun t ↦ (false, t.2.1, [t.2.2])) := by
        unfold routeTreeLevel
        dsimp only [triples, s]
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_map,
          Function.comp_def, List.append_assoc]
      have hrun_succ : GateCode.classicalRun
            (((List.range (r + 1)).flatMap (routeTreeLevel h leafBase step ctrlBase)).flatten) x =
          triples.foldl
            (fun z t ↦ GateCode.classicalRun (cswapLayers t.1 t.2.1 t.2.2).flatten z) y := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatten_append,
          GateCode.classicalRun_append, hlvl]
        exact classicalRun_parallelCswap triples hvalid hpw y
      set j₀ := k / (2 * s)
      have hj₀ : j₀ < 2 ^ r := by
        have hpow : 2 ^ r * (2 * s) = 2 ^ h := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        rw [Nat.div_lt_iff_lt_mul (by positivity), hpow]; exact hk
      let t₀ : ℕ × ℕ × ℕ :=
        (ctrlBase + (2 ^ r - 1 + j₀),
          leafBase + j₀ * (2 * s) * step,
          leafBase + (j₀ * (2 * s) + s) * step)
      have ht₀_mem : t₀ ∈ triples :=
        List.mem_map.mpr ⟨j₀, List.mem_range.mpr hj₀, rfl⟩
      have hctrl_y : ∀ j < 2 ^ r,
          readBit y (ctrlBase + (2 ^ r - 1 + j)) = routeBit h k r j := fun j hj ↦ by
        have hc_idx : 2 ^ r - 1 + j < 2 ^ h - 1 := by
          have hle : 2 ^ (r + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
          rw [pow_succ, mul_two] at hle; omega
        have hno_leaf : ¬∃ t < 2 ^ h, ctrlBase + (2 ^ r - 1 + j) = leafBase + t * step := by
          rintro ⟨t, ht, heq⟩; exact hdisj t ht _ hc_idx heq.symm
        have hnot_j0 : ctrlBase + (2 ^ r - 1 + j) ≠ leafBase + j₀ * (2 * s) * step := by
          have hpow : 2 ^ r * (2 * s) = 2 ^ h := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          have hj0_lt : j₀ * (2 * s) < 2 ^ h := by
            calc j₀ * (2 * s) < (j₀ + 1) * (2 * s) :=
                  Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j₀) (by positivity)
              _ ≤ 2 ^ r * (2 * s) := Nat.mul_le_mul_right _ hj₀
              _ = 2 ^ h := hpow
          exact (hdisj _ hj0_lt _ hc_idx).symm
        rw [hy, ite_eq_right hnot_j0, ite_eq_right hno_leaf, hbits r hr j hj]
      have hother : ∀ t ∈ triples, t ≠ t₀ → readBit y t.1 = false := by
        intro t ht hne
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
        have hjlt := List.mem_range.mp hj
        have hjne : j ≠ j₀ := fun h ↦ hne (by subst h; rfl)
        rw [hctrl_y j hjlt, routeBit, h2s]
        have : k / (2 * s) ≠ j := hjne.symm
        simp [this]
      rw [hrun_succ, foldl_cswap_single triples hvalid hpw y ht₀_mem hother]
      obtain ⟨hc₀, hu₀, hv₀, hcu₀, hcv₀, huv₀⟩ := hvalid t₀ ht₀_mem
      rw [readBit_classicalRun_cswap hc₀ hu₀ hv₀ hcu₀ hcv₀ huv₀, hctrl_y j₀ hj₀, routeBit, h2s,
        hhr1]
      have hdiv_eq : k / s = 2 * j₀ + k / s % 2 := by
        have h1 : k / (2 * s) = (k / s) / 2 := by rw [mul_comm, Nat.div_div_eq_div_mul]
        have h2 := Nat.div_add_mod (k / s) 2
        omega
      have hv_zero : readBit y (leafBase + (j₀ * (2 * s) + s) * step) = false := by
        rw [hy]
        have hne_uv : leafBase + (j₀ * (2 * s) + s) * step ≠ leafBase + j₀ * (2 * s) * step :=
          huv₀.symm
        have hpow : 2 ^ r * (2 * s) = 2 ^ h := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        have hv_lt : j₀ * (2 * s) + s < 2 ^ h := by
          have : j₀ * (2 * s) + s < (j₀ + 1) * (2 * s) := by rw [Nat.add_mul, one_mul]; omega
          calc _ < (j₀ + 1) * (2 * s) := this
            _ ≤ 2 ^ r * (2 * s) := Nat.mul_le_mul_right _ hj₀
            _ = 2 ^ h := hpow
        rw [ite_eq_right hne_uv, ite_eq_left ⟨_, hv_lt, rfl⟩]
      have hu_val : readBit y (leafBase + j₀ * (2 * s) * step) = readBit x leafBase := by
        rw [hy, ite_eq_left rfl]
      by_cases hbit : k / s % 2 = 1
      · have hpos_eq : (k / s) * s = j₀ * (2 * s) + s := by
          rw [hdiv_eq, hbit]; ring
        have htrue : (decide (k / (2 * s) = j₀) && decide (k / s % 2 = 1)) = true := by
          simp [j₀, hbit]
        rw [htrue, ite_eq_left rfl, hpos_eq]
        dsimp only [t₀]
        by_cases hqu : q = leafBase + j₀ * (2 * s) * step
        · subst hqu
          have hpow : 2 ^ r * (2 * s) = 2 ^ h := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          have hu_lt : j₀ * (2 * s) < 2 ^ h := by
            calc j₀ * (2 * s) < (j₀ + 1) * (2 * s) :=
                  Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j₀) (by positivity)
              _ ≤ 2 ^ r * (2 * s) := Nat.mul_le_mul_right _ hj₀
              _ = 2 ^ h := hpow
          have hne_u : leafBase + j₀ * (2 * s) * step ≠ leafBase + (j₀ * (2 * s) + s) * step :=
            huv₀
          rw [ite_eq_left rfl, hv_zero, ite_eq_right hne_u, ite_eq_left ⟨_, hu_lt, rfl⟩]
        · rw [ite_eq_right hqu]
          by_cases hqv : q = leafBase + (j₀ * (2 * s) + s) * step
          · subst hqv; rw [ite_eq_left rfl, ite_eq_left rfl, hu_val]
          · rw [ite_eq_right hqv, ite_eq_right hqv, hy, ite_eq_right hqu]
      · have hbit0 : k / s % 2 = 0 := by omega
        have hpos_eq : (k / s) * s = j₀ * (2 * s) := by
          rw [hdiv_eq, hbit0]; ring
        have hfls : (decide (k / (2 * s) = j₀) && decide (k / s % 2 = 1)) = false := by
          simp [hbit]
        rw [hfls, ite_eq_right Bool.false_ne_true, hpos_eq, hy]
  have hfinal := hinv h le_rfl q
  simp only [Nat.sub_self, pow_zero, Nat.div_one, mul_one] at hfinal
  exact hfinal

/-- When all control bits of `routeTreeLayers` are `false`, it acts as the identity. -/
lemma classicalRun_routeTree_inactive {m h leafBase step ctrlBase : ℕ}
    (hstep : 0 < step)
    (hleaf : leafBase + 2 ^ h * step ≤ m) (hctrl : ctrlBase + 2 ^ h ≤ m)
    (hdisj : ∀ t < 2 ^ h, ∀ c < 2 ^ h - 1, leafBase + t * step ≠ ctrlBase + c)
    (x : Fin m → Bool)
    (hfalse : ∀ r < h, ∀ j < 2 ^ r, readBit x (ctrlBase + (2 ^ r - 1 + j)) = false) :
    GateCode.classicalRun (routeTreeLayers h leafBase step ctrlBase).flatten x = x := by
  have hinv : ∀ L ≤ h,
      GateCode.classicalRun
        (((List.range L).flatMap (routeTreeLevel h leafBase step ctrlBase)).flatten) x = x := by
    intro L hL
    induction L with
    | zero => simp
    | succ r ihr =>
      have hr : r < h := by omega
      set s := 2 ^ (h - 1 - r)
      let triples : List (ℕ × ℕ × ℕ) := (List.range (2 ^ r)).map fun j ↦
        (ctrlBase + (2 ^ r - 1 + j),
          leafBase + j * (2 * s) * step,
          leafBase + (j * (2 * s) + s) * step)
      obtain ⟨hvalid, hpw⟩ := routeTreeLevel_triples_spec hstep hr hleaf hctrl hdisj
      have hlvl : (routeTreeLevel h leafBase step ctrlBase r).flatten =
          (triples.map fun t ↦ (false, t.2.1, [t.2.2])) ++
            (triples.map fun t ↦ (false, t.2.2, [t.1, t.2.1])) ++
            (triples.map fun t ↦ (false, t.2.1, [t.2.2])) := by
        unfold routeTreeLevel
        dsimp only [triples, s]
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_map,
          Function.comp_def, List.append_assoc]
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatten_append,
        GateCode.classicalRun_append, ihr (by omega), hlvl,
        classicalRun_parallelCswap triples hvalid hpw x]
      refine foldl_cswap_all_false triples hvalid x fun t ht ↦ ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
      exact hfalse r hr j (List.mem_range.mp hj)
  exact hinv h le_rfl

/-! ### Part 4: Fresh-Ancilla `CSWAP`-Hadamard Gate Executor (`execSlotLayers`) -/

lemma readBit_update {m : ℕ} (z : Fin m → Bool) (i : Fin m) (b : Bool) (q : ℕ) :
    readBit (Function.update z i b) q = if q = i.val then b else readBit z q := by
  by_cases hqm : q < m
  · rw [readBit_of_lt _ hqm, readBit_of_lt _ hqm]
    by_cases hqi : q = i.val
    · subst hqi
      have : (⟨i.val, hqm⟩ : Fin m) = i := rfl
      rw [this, Function.update_self, ite_eq_left rfl]
    · have hne : (⟨q, hqm⟩ : Fin m) ≠ i := fun h ↦ hqi (congrArg Fin.val h)
      rw [Function.update_of_ne hne, ite_eq_right hqi]
  · rw [readBit_of_le _ (not_lt.mp hqm), readBit_of_le _ (not_lt.mp hqm),
      ite_eq_right (fun (h : q = i.val) ↦ hqm (h ▸ i.isLt))]

/-- Constant-depth (`depth = 12`) gate execution gadget for one gate slot with port wires
`(p₀, p₁, p₂)`, classical mode controls `(isH, isNot, isCnot, isTof)`, clean reusable Toffoli
scratch wire `tmp`, and fresh Hadamard ancilla `hAnc`. -/
def execSlotLayers (p₀ p₁ p₂ isH isNot isCnot isTof tmp hAnc : ℕ) : List (List GateCode) :=
  cswapLayers isH p₀ hAnc ++
  [[(true, hAnc, [])]] ++
  cswapLayers isH p₀ hAnc ++
  [ [(false, p₀, [isNot])],
    [(false, p₀, [isCnot, p₁])],
    [(false, tmp, [isTof, p₁])],
    [(false, p₀, [tmp, p₂])],
    [(false, tmp, [isTof, p₁])] ]

lemma length_execSlotLayers (p₀ p₁ p₂ isH isNot isCnot isTof tmp hAnc : ℕ) :
    (execSlotLayers p₀ p₁ p₂ isH isNot isCnot isTof tmp hAnc).length = 12 := by
  unfold execSlotLayers cswapLayers; rfl

lemma execSlotLayers_eq (p₀ p₁ p₂ isH isNot isCnot isTof tmp hAnc : ℕ) :
    execSlotLayers p₀ p₁ p₂ isH isNot isCnot isTof tmp hAnc =
      cswapLayers isH p₀ hAnc ++ [[(true, hAnc, [])]] ++ cswapLayers isH p₀ hAnc ++
      [ [(false, p₀, [isNot])],
        [(false, p₀, [isCnot, p₁])],
        [(false, tmp, [isTof, p₁])],
        [(false, p₀, [tmp, p₂])],
        [(false, tmp, [isTof, p₁])] ] := by
  unfold execSlotLayers; rfl

@[fun_prop]
theorem computableInPolyTime_execSlotLayers {α : Type} {enc : α ↪ List Bool}
    {p₀ p₁ p₂ isH isNot isCnot isTof tmp hAnc : α → ℕ}
    (hp₀ : ComputableInPolyTime p₀ enc encUnary) (hp₁ : ComputableInPolyTime p₁ enc encUnary)
    (hp₂ : ComputableInPolyTime p₂ enc encUnary) (hH : ComputableInPolyTime isH enc encUnary)
    (hN : ComputableInPolyTime isNot enc encUnary) (hC : ComputableInPolyTime isCnot enc encUnary)
    (hT : ComputableInPolyTime isTof enc encUnary) (htmp : ComputableInPolyTime tmp enc encUnary)
    (hA : ComputableInPolyTime hAnc enc encUnary) :
    ComputableInPolyTime
      (fun a ↦ execSlotLayers (p₀ a) (p₁ a) (p₂ a) (isH a) (isNot a) (isCnot a)
        (isTof a) (tmp a) (hAnc a))
      enc (encList (encList encGateCode)) := by
  unfold execSlotLayers
  have h1 : ComputableInPolyTime (fun a ↦ cswapLayers (isH a) (p₀ a) (hAnc a)) enc
      (encList (encList encGateCode)) :=
    computableInPolyTime_cswapLayers hH hp₀ hA
  have h2 : ComputableInPolyTime (fun a ↦ [[(true, hAnc a, ([] : List ℕ))]]) enc
      (encList (encList encGateCode)) := by
    have gH : ComputableInPolyTime (fun a ↦ [(true, hAnc a, ([] : List ℕ))]) enc
        (encList encGateCode) := by fun_prop
    exact ComputableInPolyTime.cons' gH (ComputableInPolyTime.const [])
  have g1 : ComputableInPolyTime (fun a ↦ [(false, p₀ a, [isNot a])]) enc
      (encList encGateCode) := by fun_prop
  have g2 : ComputableInPolyTime (fun a ↦ [(false, p₀ a, [isCnot a, p₁ a])]) enc
      (encList encGateCode) := by fun_prop
  have g3 : ComputableInPolyTime (fun a ↦ [(false, tmp a, [isTof a, p₁ a])]) enc
      (encList encGateCode) := by fun_prop
  have g4 : ComputableInPolyTime (fun a ↦ [(false, p₀ a, [tmp a, p₂ a])]) enc
      (encList encGateCode) := by fun_prop
  have h3 : ComputableInPolyTime
      (fun a ↦ [[(false, p₀ a, [isNot a])], [(false, p₀ a, [isCnot a, p₁ a])],
        [(false, tmp a, [isTof a, p₁ a])], [(false, p₀ a, [tmp a, p₂ a])],
        [(false, tmp a, [isTof a, p₁ a])]])
      enc (encList (encList encGateCode)) :=
    ComputableInPolyTime.cons' g1 (ComputableInPolyTime.cons' g2
      (ComputableInPolyTime.cons' g3 (ComputableInPolyTime.cons' g4
        (ComputableInPolyTime.cons' g3 (ComputableInPolyTime.const [])))))
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' h1 h2) h1) h3

/-- Exact semantics of `execSlotLayers` on any state `ψ : Qubits m` whose support has fixed
classical mode flags `(bH, bNot, bCnot, bTof)` (at most one `true`) and clean ancillas
`tmp = false, hAnc = false`. -/
lemma eval_execSlotLayers {m p₀ p₁ p₂ isH isNot isCnot isTof tmp hAnc : ℕ}
    (hnd : [p₀, p₁, p₂, isH, isNot, isCnot, isTof, tmp, hAnc].Nodup)
    (hlt : ∀ w ∈ [p₀, p₁, p₂, isH, isNot, isCnot, isTof, tmp, hAnc], w < m)
    (bH bNot bCnot bTof : Bool)
    (hmut : (bH = true → bNot = false ∧ bCnot = false ∧ bTof = false) ∧
      (bNot = true → bCnot = false ∧ bTof = false) ∧
      (bCnot = true → bTof = false))
    (ψ : Qubits m)
    (hsupp : ∀ z : Fin m → Bool, ψ.ofLp z ≠ 0 →
      readBit z isH = bH ∧ readBit z isNot = bNot ∧
      readBit z isCnot = bCnot ∧ readBit z isTof = bTof ∧
      readBit z tmp = false ∧ readBit z hAnc = false)
    (y : Fin m → Bool) :
    (Circuit.eval (Circuit.ofCodes m
      (execSlotLayers p₀ p₁ p₂ isH isNot isCnot isTof tmp hAnc).flatten) ψ).ofLp y =
      if bH then
        (if readBit y hAnc = false then
          ((Real.sqrt 2)⁻¹ : ℝ) *
            (ψ.ofLp (Function.update y ⟨p₀, hlt p₀ (by simp)⟩ false) +
              (if readBit y p₀ then (-1 : ℂ) else 1) *
                ψ.ofLp (Function.update y ⟨p₀, hlt p₀ (by simp)⟩ true))
        else 0)
      else
        ((Real.sqrt 2)⁻¹ : ℝ) *
          ψ.ofLp (Function.update
            (Function.update y ⟨p₀, hlt p₀ (by simp)⟩
              (readBit y p₀ ^^ (bNot || (bCnot && readBit y p₁) ||
                (bTof && readBit y p₁ && readBit y p₂))))
            ⟨hAnc, hlt hAnc (by simp)⟩ false) := by
  have hp₀ : p₀ < m := hlt p₀ (by simp)
  have hp₁ : p₁ < m := hlt p₁ (by simp)
  have hp₂ : p₂ < m := hlt p₂ (by simp)
  have hisH : isH < m := hlt isH (by simp)
  have hisNot : isNot < m := hlt isNot (by simp)
  have hisCnot : isCnot < m := hlt isCnot (by simp)
  have hisTof : isTof < m := hlt isTof (by simp)
  have htmp : tmp < m := hlt tmp (by simp)
  have hhAnc : hAnc < m := hlt hAnc (by simp)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  have hp01 : p₀ ≠ p₁ := hnd.1.1
  have hp02 : p₀ ≠ p₂ := hnd.1.2.1
  have hp0H : p₀ ≠ isH := hnd.1.2.2.1
  have hp0N : p₀ ≠ isNot := hnd.1.2.2.2.1
  have hp0C : p₀ ≠ isCnot := hnd.1.2.2.2.2.1
  have hp0T : p₀ ≠ isTof := hnd.1.2.2.2.2.2.1
  have hp0tmp : p₀ ≠ tmp := hnd.1.2.2.2.2.2.2.1
  have hp0A : p₀ ≠ hAnc := hnd.1.2.2.2.2.2.2.2
  have hp12 : p₁ ≠ p₂ := hnd.2.1.1
  have hp1H : p₁ ≠ isH := hnd.2.1.2.1
  have hp1N : p₁ ≠ isNot := hnd.2.1.2.2.1
  have hp1C : p₁ ≠ isCnot := hnd.2.1.2.2.2.1
  have hp1T : p₁ ≠ isTof := hnd.2.1.2.2.2.2.1
  have hp1tmp : p₁ ≠ tmp := hnd.2.1.2.2.2.2.2.1
  have hp1A : p₁ ≠ hAnc := hnd.2.1.2.2.2.2.2.2
  have hp2H : p₂ ≠ isH := hnd.2.2.1.1
  have hp2N : p₂ ≠ isNot := hnd.2.2.1.2.1
  have hp2C : p₂ ≠ isCnot := hnd.2.2.1.2.2.1
  have hp2T : p₂ ≠ isTof := hnd.2.2.1.2.2.2.1
  have hp2tmp : p₂ ≠ tmp := hnd.2.2.1.2.2.2.2.1
  have hp2A : p₂ ≠ hAnc := hnd.2.2.1.2.2.2.2.2
  have hHN : isH ≠ isNot := hnd.2.2.2.1.1
  have hHC : isH ≠ isCnot := hnd.2.2.2.1.2.1
  have hHT : isH ≠ isTof := hnd.2.2.2.1.2.2.1
  have hHtmp : isH ≠ tmp := hnd.2.2.2.1.2.2.2.1
  have hHA : isH ≠ hAnc := hnd.2.2.2.1.2.2.2.2
  have hNC : isNot ≠ isCnot := hnd.2.2.2.2.1.1
  have hNT : isNot ≠ isTof := hnd.2.2.2.2.1.2.1
  have hNtmp : isNot ≠ tmp := hnd.2.2.2.2.1.2.2.1
  have hNA : isNot ≠ hAnc := hnd.2.2.2.2.1.2.2.2
  have hCT : isCnot ≠ isTof := hnd.2.2.2.2.2.1.1
  have hCtmp : isCnot ≠ tmp := hnd.2.2.2.2.2.1.2.1
  have hCA : isCnot ≠ hAnc := hnd.2.2.2.2.2.1.2.2
  have hTtmp : isTof ≠ tmp := hnd.2.2.2.2.2.2.1.1
  have hTA : isTof ≠ hAnc := hnd.2.2.2.2.2.2.1.2
  have htmpA : tmp ≠ hAnc := hnd.2.2.2.2.2.2.2.1
  set cs := (cswapLayers isH p₀ hAnc).flatten
  set post : List GateCode :=
    [(false, p₀, [isNot]), (false, p₀, [isCnot, p₁]),
     (false, tmp, [isTof, p₁]), (false, p₀, [tmp, p₂]), (false, tmp, [isTof, p₁])]
  have hcs_cl : GateCode.IsClassical m cs :=
    isClassical_cswapLayers hisH hp₀ hhAnc hp0H.symm hHA hp0A
  have hpost_cl : GateCode.IsClassical m post := by
    intro g hg
    simp only [post, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, by simp [GateCode.WellFormed, hp₀, hisNot, hp0N]⟩
    · exact ⟨rfl, by simp [GateCode.WellFormed, hp₀, hisCnot, hp₁, hp0C, hp01, hp1C.symm]⟩
    · exact ⟨rfl, by simp [GateCode.WellFormed, htmp, hisTof, hp₁, hTtmp.symm, hp1tmp.symm,
        hp1T.symm]⟩
    · exact ⟨rfl, by simp [GateCode.WellFormed, hp₀, htmp, hp₂, hp0tmp, hp02, hp2tmp.symm]⟩
    · exact ⟨rfl, by simp [GateCode.WellFormed, htmp, hisTof, hp₁, hTtmp.symm, hp1tmp.symm,
        hp1T.symm]⟩
  have hflat : (execSlotLayers p₀ p₁ p₂ isH isNot isCnot isTof tmp hAnc).flatten =
      cs ++ [(true, hAnc, [])] ++ (cs ++ post) := by
    simp [execSlotLayers, cs, post, List.append_assoc]
  rw [hflat, Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.ofCodes_append,
    Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_ofCodes_apply hpost_cl, Circuit.eval_ofCodes_apply hcs_cl,
    eval_hadamardCode_apply hhAnc, Circuit.eval_ofCodes_apply hcs_cl,
    Circuit.eval_ofCodes_apply hcs_cl]
  -- Since `cswapLayers` is a palindrome of 3 gates, `classicalUnrun cs = classicalRun cs`!
  have hcs_unrun : ∀ z : Fin m → Bool, GateCode.classicalUnrun cs z = GateCode.classicalRun cs z :=
    fun z ↦ by
      simp [cs, cswapLayers, GateCode.classicalUnrun, GateCode.classicalRun]
  simp_rw [hcs_unrun]
  -- Analyze `z₁ := classicalUnrun post y` one gate at a time (zero blowup!).
  set y4 := GateCode.classicalStep (false, tmp, [isTof, p₁]) y
  set y3 := GateCode.classicalStep (false, p₀, [tmp, p₂]) y4
  set y2 := GateCode.classicalStep (false, tmp, [isTof, p₁]) y3
  set y1 := GateCode.classicalStep (false, p₀, [isCnot, p₁]) y2
  set z₁ := GateCode.classicalUnrun post y
  have hz₁_def : z₁ = GateCode.classicalStep (false, p₀, [isNot]) y1 := rfl
  have hy4 : ∀ q, readBit y4 q =
      if q = tmp then readBit y tmp ^^ (readBit y isTof && readBit y p₁) else readBit y q := by
    intro q
    simp only [y4, GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
      List.all_cons, List.all_nil, Bool.and_true, htmp, and_true]
    by_cases h : q = tmp <;> simp [h]
  have hy3 : ∀ q, readBit y3 q =
      if q = p₀ then readBit y p₀ ^^ ((readBit y tmp ^^ (readBit y isTof && readBit y p₁)) &&
        readBit y p₂)
      else readBit y4 q := by
    intro q
    simp only [y3, GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
      List.all_cons, List.all_nil, Bool.and_true, hp₀, and_true]
    by_cases h : q = p₀
    · subst h; simp [hy4, hp0tmp, hp2tmp]
    · simp [h]
  have hy2 : ∀ q, readBit y2 q =
      if q = p₀ then readBit y p₀ ^^ ((readBit y tmp ^^ (readBit y isTof && readBit y p₁)) &&
        readBit y p₂)
      else readBit y q := by
    intro q
    simp only [y2, GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
      List.all_cons, List.all_nil, Bool.and_true, htmp, and_true]
    by_cases h : q = tmp
    · subst h
      simp [hy3, hy4, hp0tmp.symm, hp0T.symm, hp01.symm, hTtmp, hp1tmp]
    · simp [h, hy3, hy4]
  have hy1 : ∀ q, readBit y1 q =
      if q = p₀ then
        readBit y p₀ ^^ ((readBit y tmp ^^ (readBit y isTof && readBit y p₁)) && readBit y p₂) ^^
          (readBit y isCnot && readBit y p₁)
      else readBit y q := by
    intro q
    simp only [y1, GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
      List.all_cons, List.all_nil, Bool.and_true, hp₀, and_true]
    by_cases h : q = p₀
    · subst h; simp [hy2, hp0C.symm, hp01.symm]
    · simp [h, hy2]
  have hz₁ : ∀ q, readBit z₁ q =
      if q = p₀ then
        readBit y p₀ ^^ (readBit y isNot ^^ (readBit y isCnot && readBit y p₁) ^^
          ((readBit y tmp ^^ (readBit y isTof && readBit y p₁)) && readBit y p₂))
      else readBit y q := by
    intro q
    rw [hz₁_def, GateCode.readBit_classicalStep]
    simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
      Bool.and_true, hp₀, and_true]
    by_cases h : q = p₀
    · subst h
      simp only [hy1, ↓reduceIte, hp0N.symm]
      cases readBit y q <;> cases readBit y isNot <;> cases readBit y isCnot <;>
        cases readBit y isTof <;> cases readBit y p₁ <;> cases readBit y p₂ <;>
        cases readBit y tmp <;> rfl
    · simp [h, hy1]
  -- Helper: check what `readBit` gives on `classicalRun cs` composed with `update hAnc b`:
  have hcs_read : ∀ (z : Fin m → Bool) (q : ℕ),
      readBit (GateCode.classicalRun cs z) q =
        if readBit z isH then
          (if q = p₀ then readBit z hAnc else if q = hAnc then readBit z p₀ else readBit z q)
        else readBit z q :=
    readBit_classicalRun_cswap hisH hp₀ hhAnc hp0H.symm hHA hp0A
  -- Check whether `y` has valid fixed classical bits (`isH, isNot, isCnot, isTof, tmp`):
  by_cases hfix : readBit y isH = bH ∧ readBit y isNot = bNot ∧
      readBit y isCnot = bCnot ∧ readBit y isTof = bTof ∧ readBit y tmp = false
  · rcases hfix with ⟨hyH, hyN, hyC, hyT, hyTmp⟩
    have hz₁_flags : readBit z₁ isH = bH ∧ readBit z₁ isNot = bNot ∧
        readBit z₁ isCnot = bCnot ∧ readBit z₁ isTof = bTof ∧ readBit z₁ tmp = false := by
      simp [hz₁, hp0H.symm, hp0N.symm, hp0C.symm, hp0T.symm, hp0tmp.symm,
        hyH, hyN, hyC, hyT, hyTmp]
    cases hbH : bH
    · -- `bH = false`: `cs` acts as identity!
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcs_z1 : GateCode.classicalRun cs z₁ = z₁ := by
        refine funext_readBit fun q ↦ by rw [hcs_read, hz₁_flags.1, hbH]; simp
      have hcs_upd : ∀ b : Bool,
          GateCode.classicalRun cs (Function.update z₁ ⟨hAnc, hhAnc⟩ b) =
            Function.update z₁ ⟨hAnc, hhAnc⟩ b := fun b ↦ by
        refine funext_readBit fun q ↦ ?_
        rw [hcs_read]
        have hH : readBit (Function.update z₁ ⟨hAnc, hhAnc⟩ b) isH = false := by
          rw [readBit_update, ite_eq_right hHA, hz₁_flags.1, hbH]
        simp [hH]
      rw [hcs_z1, hcs_upd false, hcs_upd true]
      have hpsi1_zero : ψ.ofLp (Function.update z₁ ⟨hAnc, hhAnc⟩ true) = 0 := by
        by_contra hne
        have hA := (hsupp _ hne).2.2.2.2.2
        rw [readBit_of_lt _ hhAnc, Function.update_self] at hA
        simp at hA
      rw [hpsi1_zero, mul_zero, add_zero]
      congr 1
      refine congrArg ψ.ofLp (funext_readBit fun q ↦ ?_)
      rw [readBit_update, readBit_update, readBit_update]
      by_cases hqA : q = hAnc
      · subst hqA; simp
      · simp only [hqA, ↓reduceIte, hz₁]
        by_cases hqp0 : q = p₀
        · subst hqp0
          simp only [↓reduceIte, hyN, hyC, hyT, hyTmp, Bool.false_xor]
          cases bNot <;> cases bCnot <;> cases bTof <;> simp_all
        · simp [hqp0]
    · -- `bH = true`: by `hmut.1`, `bNot = bCnot = bTof = false`, so `z₁ = y`!
      obtain ⟨hbN, hbC, hbT⟩ := hmut.1 hbH
      simp only [↓reduceIte]
      have hz₁_eq : z₁ = y := by
        refine funext_readBit fun q ↦ ?_
        rw [hz₁, hyN, hyC, hyT, hyTmp, hbN, hbC, hbT]
        by_cases hqp0 : q = p₀ <;> simp [hqp0]
      rw [hz₁_eq]
      have hcs_y : ∀ q, readBit (GateCode.classicalRun cs y) q =
          if q = p₀ then readBit y hAnc else if q = hAnc then readBit y p₀ else readBit y q := by
        intro q; rw [hcs_read, hyH, hbH]; simp
      have hbit_A : (GateCode.classicalRun cs y) ⟨hAnc, hhAnc⟩ = readBit y p₀ := by
        rw [← readBit_of_lt (GateCode.classicalRun cs y) hhAnc, hcs_y,
          ite_eq_right hp0A.symm, ite_eq_left rfl]
      have hupd_cs : ∀ b : Bool,
          GateCode.classicalRun cs (Function.update (GateCode.classicalRun cs y) ⟨hAnc, hhAnc⟩ b) =
            Function.update y ⟨p₀, hp₀⟩ b := fun b ↦ by
        refine funext_readBit fun q ↦ ?_
        have hH' : readBit (Function.update (GateCode.classicalRun cs y) ⟨hAnc, hhAnc⟩ b) isH =
            true := by
          rw [readBit_update, ite_eq_right hHA, hcs_y, ite_eq_right hp0H.symm, ite_eq_right hHA,
            hyH, hbH]
        rw [hcs_read, hH', ite_eq_left rfl]
        simp only [readBit_update, hcs_y]
        by_cases hqp0 : q = p₀
        · subst hqp0; simp
        · by_cases hqA : q = hAnc
          · subst hqA; simp [hp0A, hp0A.symm]
          · simp [hqp0, hqA]
      rw [hupd_cs false, hupd_cs true, hbit_A]
      by_cases hyA : readBit y hAnc = false
      · rw [ite_eq_left hyA]
      · rw [ite_eq_right hyA]
        have hz0 : ψ.ofLp (Function.update y ⟨p₀, hp₀⟩ false) = 0 := by
          by_contra hne
          have := (hsupp _ hne).2.2.2.2.2
          rw [readBit_update, ite_eq_right hp0A.symm] at this
          exact hyA this
        have hz1 : ψ.ofLp (Function.update y ⟨p₀, hp₀⟩ true) = 0 := by
          by_contra hne
          have := (hsupp _ hne).2.2.2.2.2
          rw [readBit_update, ite_eq_right hp0A.symm] at this
          exact hyA this
        rw [hz0, hz1]; ring
  · -- `y` violates at least one fixed classical flag `(isH, isNot, isCnot, isTof, tmp)`:
    -- every state queried on BOTH LHS and RHS has the same fixed flags as `y`, so `ψ` is `0`!
    have hzero_of_same : ∀ z : Fin m → Bool,
        (readBit z isH = readBit y isH ∧ readBit z isNot = readBit y isNot ∧
          readBit z isCnot = readBit y isCnot ∧ readBit z isTof = readBit y isTof ∧
          readBit z tmp = readBit y tmp) → ψ.ofLp z = 0 := by
      intro z ⟨h1, h2, h3, h4, h5⟩
      by_contra hne
      have hs := hsupp z hne
      exact hfix ⟨h1.symm.trans hs.1, h2.symm.trans hs.2.1, h3.symm.trans hs.2.2.1,
        h4.symm.trans hs.2.2.2.1, h5.symm.trans hs.2.2.2.2.1⟩
    have hcs_fix : ∀ (z : Fin m → Bool) (q : ℕ), q ≠ p₀ → q ≠ hAnc →
        readBit (GateCode.classicalRun cs z) q = readBit z q := fun z q hq1 hq2 ↦ by
      rw [hcs_read]; by_cases hH : readBit z isH = true <;> simp [hH, hq1, hq2]
    have hflags_z1 : readBit z₁ isH = readBit y isH ∧ readBit z₁ isNot = readBit y isNot ∧
        readBit z₁ isCnot = readBit y isCnot ∧ readBit z₁ isTof = readBit y isTof ∧
        readBit z₁ tmp = readBit y tmp := by
      simp [hz₁, hp0H.symm, hp0N.symm, hp0C.symm, hp0T.symm, hp0tmp.symm]
    have hflags_lhs : ∀ b : Bool,
        let w := GateCode.classicalRun cs
          (Function.update (GateCode.classicalRun cs z₁) ⟨hAnc, hhAnc⟩ b)
        readBit w isH = readBit y isH ∧ readBit w isNot = readBit y isNot ∧
          readBit w isCnot = readBit y isCnot ∧ readBit w isTof = readBit y isTof ∧
          readBit w tmp = readBit y tmp := fun b ↦ by
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hcs_fix _ _ hp0H.symm hHA, readBit_update, ite_eq_right hHA,
          hcs_fix _ _ hp0H.symm hHA, hflags_z1.1]
      · rw [hcs_fix _ _ hp0N.symm hNA, readBit_update, ite_eq_right hNA,
          hcs_fix _ _ hp0N.symm hNA, hflags_z1.2.1]
      · rw [hcs_fix _ _ hp0C.symm hCA, readBit_update, ite_eq_right hCA,
          hcs_fix _ _ hp0C.symm hCA, hflags_z1.2.2.1]
      · rw [hcs_fix _ _ hp0T.symm hTA, readBit_update, ite_eq_right hTA,
          hcs_fix _ _ hp0T.symm hTA, hflags_z1.2.2.2.1]
      · rw [hcs_fix _ _ hp0tmp.symm htmpA, readBit_update, ite_eq_right htmpA,
          hcs_fix _ _ hp0tmp.symm htmpA, hflags_z1.2.2.2.2]
    have hlhs0 : ψ.ofLp (GateCode.classicalRun cs
          (Function.update (GateCode.classicalRun cs z₁) ⟨hAnc, hhAnc⟩ false)) = 0 :=
      hzero_of_same _ (hflags_lhs false)
    have hlhs1 : ψ.ofLp (GateCode.classicalRun cs
          (Function.update (GateCode.classicalRun cs z₁) ⟨hAnc, hhAnc⟩ true)) = 0 :=
      hzero_of_same _ (hflags_lhs true)
    rw [hlhs0, hlhs1, mul_zero, add_zero, mul_zero]
    cases bH
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hr : ψ.ofLp (Function.update
            (Function.update y ⟨p₀, hp₀⟩
              (readBit y p₀ ^^ (bNot || (bCnot && readBit y p₁) ||
                (bTof && readBit y p₁ && readBit y p₂))))
            ⟨hAnc, hhAnc⟩ false) = 0 :=
        hzero_of_same _ (by simp [readBit_update, hp0H.symm, hp0N.symm, hp0C.symm, hp0T.symm,
          hp0tmp.symm, hHA, hNA, hCA, hTA, htmpA])
      rw [hr, mul_zero]
    · simp only [↓reduceIte]
      by_cases hyA : readBit y hAnc = false
      · simp only [hyA, ↓reduceIte]
        have hr0 : ψ.ofLp (Function.update y ⟨p₀, hp₀⟩ false) = 0 :=
          hzero_of_same _ (by simp [readBit_update, hp0H.symm, hp0N.symm, hp0C.symm, hp0T.symm,
            hp0tmp.symm])
        have hr1 : ψ.ofLp (Function.update y ⟨p₀, hp₀⟩ true) = 0 :=
          hzero_of_same _ (by simp [readBit_update, hp0H.symm, hp0N.symm, hp0C.symm, hp0T.symm,
            hp0tmp.symm])
        rw [hr0, hr1]; ring
      · simp [hyA]

end Papers.arxiv_2608_19158
