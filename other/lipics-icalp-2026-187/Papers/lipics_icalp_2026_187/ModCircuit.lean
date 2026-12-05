module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Pago ${ }^{\text {® }}$, "Optimal
   Lower Bounds for Symmetric Modular Circuits", lipics-icalp-2026-187, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.187. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Index
public import Papers.lipics_icalp_2026_187.GroupSupports
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Symmetric Modular Counting Circuits (`MOD_m`-Circuits)

Formalizes `MOD_m`-circuits (with arbitrary multiedge fan-in and topological rank witness),
evaluation semantics, circuit automorphisms, `Γ`-symmetry and rigidity, Lemma 4 (evaluation
equivariance), Lemma 25 / Claims 26–28 (rigidification), and Definition 5 (supports of gates).
-/

namespace Papers.lipics_icalp_2026_187

open scoped BigOperators

public section

section CircuitDefs

/-- Label of a gate in a `MOD_m`-circuit: either a unique variable input `i : ι` or an internal
`MOD_m^R` gate with accepting residue set `R ⊆ ZMod m`. -/
inductive GateLabel (m : ℕ) (ι : Type*) : Type _ where
  | input (i : ι) : GateLabel m ι
  | mod (accept : Finset (ZMod m)) : GateLabel m ι
  deriving DecidableEq

/-- A `MOD_m`-circuit on input variables indexed by `ι`, with finite gate set `Fin numGates`,
wire multiplicities `wireMult u v` (edges directed from `u` to `v`), topological rank witness
`rank`, and unique input gates for each variable. -/
structure ModCircuit (m : ℕ) (ι : Type*) [Fintype ι] where
  /-- Number of gates in the circuit. -/
  numGates : ℕ
  /-- Label of each gate (either an input variable or an accepting residue set mod `m`). -/
  label : Fin numGates → GateLabel m ι
  /-- Wire multiplicity from gate `u` to gate `v`. -/
  wireMult : Fin numGates → Fin numGates → ℕ
  /-- Topological ordering witness ensuring acyclicity. -/
  rank : Fin numGates → ℕ
  /-- Designated output gate index. -/
  outputGate : Fin numGates
  rank_lt_of_wire : ∀ u v, 0 < wireMult u v → rank u < rank v
  input_no_wires : ∀ u v i, label v = GateLabel.input i → wireMult u v = 0
  input_unique : ∀ i, ∃! g, label g = GateLabel.input i

/-- Total number of wires (counted with multiplicities) in `C`. -/
@[expose] def ModCircuit.numWires {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι) : ℕ :=
  ∑ u : Fin C.numGates, ∑ v : Fin C.numGates, C.wireMult u v

theorem ModCircuit.numWires_eq {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι) :
    C.numWires = ∑ u : Fin C.numGates, ∑ v : Fin C.numGates, C.wireMult u v := rfl

/-- Circuit size `|C| = |V(C)| + |E(C)|`. -/
@[expose] def ModCircuit.size {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι) : ℕ :=
  C.numGates + C.numWires

/-- Bounded auxiliary depth computation for `ModCircuit.gateDepth`. -/
@[expose] def ModCircuit.gateDepthAux {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι) :
    ℕ → Fin C.numGates → ℕ
  | 0, _ => 0
  | r + 1, g =>
      Finset.univ.sup (fun u => if 0 < C.wireMult u g then C.gateDepthAux r u + 1 else 0)

theorem ModCircuit.gateDepthAux_eq_of_le {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι) :
    ∀ (r₁ r₂ : ℕ) (g : Fin C.numGates), C.rank g ≤ r₁ → r₁ ≤ r₂ →
      C.gateDepthAux r₁ g = C.gateDepthAux r₂ g
  | 0, r₂, g, hrank, _ => by
    induction r₂ with
    | zero => rfl
    | succ r₂ _ =>
      simp only [gateDepthAux]
      symm
      apply Nat.eq_zero_of_le_zero
      refine Finset.sup_le fun u _ => ?_
      by_cases hw : 0 < C.wireMult u g
      · have hlt := C.rank_lt_of_wire u g hw
        omega
      · simp [hw]
  | r₁ + 1, 0, _, _, hle => by omega
  | r₁ + 1, r₂ + 1, g, hrank, hle => by
    simp only [gateDepthAux]
    refine Finset.sup_congr rfl fun u _ => ?_
    by_cases hw : 0 < C.wireMult u g
    · have hlt := C.rank_lt_of_wire u g hw
      simp only [hw, ↓reduceIte]
      rw [gateDepthAux_eq_of_le C r₁ r₂ u (by omega) (by omega)]
    · simp [hw]

/-- The depth of gate `g` in `C` (maximum wire-length of a path from an input/source to `g`). -/
@[expose] def ModCircuit.gateDepth {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (g : Fin C.numGates) : ℕ :=
  C.gateDepthAux (C.rank g) g

theorem ModCircuit.gateDepth_eq_zero_of_rank {m : ℕ} {ι : Type*} [Fintype ι]
    (C : ModCircuit m ι) {g : Fin C.numGates} (hr : C.rank g = 0) : C.gateDepth g = 0 := by
  simp [ModCircuit.gateDepth, hr, ModCircuit.gateDepthAux]

theorem ModCircuit.gateDepth_eq_sup {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (g : Fin C.numGates) :
    C.gateDepth g =
      Finset.univ.sup (fun u => if 0 < C.wireMult u g then C.gateDepth u + 1 else 0) := by
  have h1 : C.gateDepth g = C.gateDepthAux (C.rank g + 1) g :=
    C.gateDepthAux_eq_of_le (C.rank g) (C.rank g + 1) g le_rfl (Nat.le_succ _)
  rw [h1, gateDepthAux]
  refine Finset.sup_congr rfl fun u _ => ?_
  by_cases hw : 0 < C.wireMult u g
  · have hlt := C.rank_lt_of_wire u g hw
    simp only [hw, ↓reduceIte]
    rw [← C.gateDepthAux_eq_of_le (C.rank u) (C.rank g) u le_rfl hlt.le]
    rfl
  · simp [hw]

theorem ModCircuit.gateDepth_lt_of_wire {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    {u v : Fin C.numGates} (hw : 0 < C.wireMult u v) : C.gateDepth u < C.gateDepth v := by
  rw [C.gateDepth_eq_sup v]
  have hle : (if 0 < C.wireMult u v then C.gateDepth u + 1 else 0) ≤
      Finset.univ.sup (fun w => if 0 < C.wireMult w v then C.gateDepth w + 1 else 0) :=
    Finset.le_sup (f := fun w => if 0 < C.wireMult w v then C.gateDepth w + 1 else 0)
      (Finset.mem_univ u)
  simp only [hw, ↓reduceIte] at hle
  omega

/-- Circuit depth: depth of the output gate. -/
@[expose] def ModCircuit.depth {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι) : ℕ :=
  C.gateDepth C.outputGate

theorem ModCircuit.depth_eq {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι) :
    C.depth = C.gateDepth C.outputGate := rfl

/-- Bounded auxiliary evaluation of a `ModCircuit` gate. -/
@[expose] def ModCircuit.evalGateAux {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (x : ι → Bool) : ℕ → Fin C.numGates → Bool
  | 0, g => match C.label g with
    | GateLabel.input i => x i
    | GateLabel.mod R => decide (((0 : ℕ) : ZMod m) ∈ R)
  | r + 1, g => match C.label g with
    | GateLabel.input i => x i
    | GateLabel.mod R =>
        decide (((∑ u : Fin C.numGates,
          C.wireMult u g * if C.evalGateAux x r u then 1 else 0 : ℕ) : ZMod m) ∈ R)

theorem ModCircuit.evalGateAux_eq_of_le {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (x : ι → Bool) :
    ∀ (r₁ r₂ : ℕ) (g : Fin C.numGates), C.rank g ≤ r₁ → r₁ ≤ r₂ →
      C.evalGateAux x r₁ g = C.evalGateAux x r₂ g
  | 0, r₂, g, hrank, _ => by
    induction r₂ with
    | zero => rfl
    | succ r₂ _ =>
      cases hlab : C.label g with
      | input i => simp [evalGateAux, hlab]
      | mod R =>
        simp only [evalGateAux, hlab]
        have hzero : ∀ u : Fin C.numGates, C.wireMult u g = 0 := by
          intro u
          by_contra hne
          have hlt := C.rank_lt_of_wire u g (Nat.pos_of_ne_zero hne)
          omega
        simp [hzero]
  | r₁ + 1, 0, _, _, hle => by omega
  | r₁ + 1, r₂ + 1, g, hrank, hle => by
    cases hlab : C.label g with
    | input i => simp [evalGateAux, hlab]
    | mod R =>
      simp only [evalGateAux, hlab]
      congr 1; congr 1; apply congrArg Nat.cast
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hw : C.wireMult u g = 0
      · simp [hw]
      · have hlt := C.rank_lt_of_wire u g (Nat.pos_of_ne_zero hw)
        rw [evalGateAux_eq_of_le C x r₁ r₂ u (by omega) (by omega)]

/-- Value computed at gate `g` of `C` on assignment `x : ι → Bool`. -/
@[expose] def ModCircuit.evalGate {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (x : ι → Bool) (g : Fin C.numGates) : Bool :=
  C.evalGateAux x (C.rank g) g

theorem ModCircuit.evalGate_input {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (x : ι → Bool) {g : Fin C.numGates} {i : ι} (h : C.label g = GateLabel.input i) :
    C.evalGate x g = x i := by
  unfold evalGate
  cases hrank : C.rank g with
  | zero => simp [evalGateAux, h]
  | succ r => simp [evalGateAux, h]

theorem ModCircuit.evalGate_mod {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (x : ι → Bool) {g : Fin C.numGates} {R : Finset (ZMod m)}
    (h : C.label g = GateLabel.mod R) :
    C.evalGate x g = decide (((∑ u : Fin C.numGates,
      C.wireMult u g * if C.evalGate x u then 1 else 0 : ℕ) : ZMod m) ∈ R) := by
  have h1 : C.evalGate x g = C.evalGateAux x (C.rank g + 1) g :=
    C.evalGateAux_eq_of_le x (C.rank g) (C.rank g + 1) g le_rfl (Nat.le_succ _)
  rw [h1]
  simp only [evalGateAux, h]
  congr 1; congr 1; apply congrArg Nat.cast
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hw : C.wireMult u g = 0
  · simp [hw]
  · have hlt := C.rank_lt_of_wire u g (Nat.pos_of_ne_zero hw)
    rw [← C.evalGateAux_eq_of_le x (C.rank u) (C.rank g) u le_rfl hlt.le]
    rfl

/-- Boolean value computed by `C` at its designated output gate on assignment `x`. -/
@[expose] def ModCircuit.eval {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (x : ι → Bool) : Bool :=
  C.evalGate x C.outputGate

/-- `C` computes Boolean function `f : (ι → Bool) → Bool`. -/
@[expose] def ModCircuit.Computes {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (f : (ι → Bool) → Bool) : Prop :=
  ∀ x, C.eval x = f x

/-- The unique input gate of `C` labelled with variable `i : ι`. -/
noncomputable def ModCircuit.inputGate {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (i : ι) : Fin C.numGates :=
  Classical.choose (C.input_unique i).exists

theorem ModCircuit.label_inputGate {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι) (i : ι) :
    C.label (C.inputGate i) = GateLabel.input i :=
  Classical.choose_spec (C.input_unique i).exists

theorem ModCircuit.eq_inputGate_of_label {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    {g : Fin C.numGates} {i : ι} (hg : C.label g = GateLabel.input i) :
    g = C.inputGate i :=
  (C.input_unique i).unique hg (C.label_inputGate i)

theorem ModCircuit.inputGate_injective {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι) :
    Function.Injective C.inputGate := by
  intro i j hij
  have h1 := C.label_inputGate i
  rw [hij, C.label_inputGate j] at h1
  exact (GateLabel.input.inj h1).symm

theorem ModCircuit.evalGate_inputGate {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (x : ι → Bool) (i : ι) : C.evalGate x (C.inputGate i) = x i :=
  C.evalGate_input x (C.label_inputGate i)

end CircuitDefs

section Automorphisms

/-- Predicate asserting that `σ : Equiv.Perm (Fin C.numGates)` is a circuit automorphism of `C`
(preserving output gate, wire multiplicities, internal `MOD_m^R` labels, and the set of input
gates). -/
@[expose] def ModCircuit.IsAut {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (σ : Equiv.Perm (Fin C.numGates)) : Prop :=
  σ C.outputGate = C.outputGate ∧
    (∀ u v, C.wireMult (σ u) (σ v) = C.wireMult u v) ∧
    (∀ g R, C.label g = GateLabel.mod R → C.label (σ g) = GateLabel.mod R) ∧
    (∀ g, (∃ i, C.label g = GateLabel.input i) ↔ (∃ i, C.label (σ g) = GateLabel.input i))

/-- Automorphism group `Aut(C) ≤ Equiv.Perm (Fin C.numGates)` of a `MOD_m`-circuit `C`. -/
@[expose] def ModCircuit.Aut {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι) :
    Subgroup (Equiv.Perm (Fin C.numGates)) where
  carrier := { σ | C.IsAut σ }
  one_mem' := ⟨rfl, fun _ _ => rfl, fun _ _ h => h, fun _ => Iff.rfl⟩
  mul_mem' {σ₁ σ₂} h₁ h₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change σ₁ (σ₂ C.outputGate) = C.outputGate
      rw [h₂.1, h₁.1]
    · intro u v
      change C.wireMult (σ₁ (σ₂ u)) (σ₁ (σ₂ v)) = C.wireMult u v
      rw [h₁.2.1, h₂.2.1]
    · intro g R hg
      exact h₁.2.2.1 _ R (h₂.2.2.1 g R hg)
    · intro g
      exact (h₂.2.2.2 g).trans (h₁.2.2.2 (σ₂ g))
  inv_mem' {σ} h := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply σ.injective
      have hinv : σ (σ⁻¹ C.outputGate) = C.outputGate := Equiv.apply_symm_apply σ C.outputGate
      rw [hinv]
      exact h.1.symm
    · intro u v
      have hw := h.2.1 (σ⁻¹ u) (σ⁻¹ v)
      have hu : σ (σ⁻¹ u) = u := Equiv.apply_symm_apply σ u
      have hv : σ (σ⁻¹ v) = v := Equiv.apply_symm_apply σ v
      rw [hu, hv] at hw
      exact hw.symm
    · intro g R hg
      have hg_inv : σ (σ⁻¹ g) = g := Equiv.apply_symm_apply σ g
      cases hlab : C.label (σ⁻¹ g) with
      | input i =>
        exfalso
        have hex : ∃ j, C.label (σ (σ⁻¹ g)) = GateLabel.input j := (h.2.2.2 _).1 ⟨i, hlab⟩
        rw [hg_inv, hg] at hex
        rcases hex with ⟨j, hj⟩
        cases hj
      | mod R' =>
        have hm := h.2.2.1 (σ⁻¹ g) R' hlab
        rw [hg_inv, hg] at hm
        rw [GateLabel.mod.inj hm]
    · intro g
      have hb := h.2.2.2 (σ⁻¹ g)
      have hg_inv : σ (σ⁻¹ g) = g := Equiv.apply_symm_apply σ g
      rw [hg_inv] at hb
      exact hb.symm

theorem ModCircuit.mem_Aut {m : ℕ} {ι : Type*} [Fintype ι] {C : ModCircuit m ι}
    {σ : Equiv.Perm (Fin C.numGates)} : σ ∈ C.Aut ↔ C.IsAut σ := Iff.rfl

private lemma aut_input_map {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (σ : C.Aut) (i : ι) : ∃ j : ι, σ.1 (C.inputGate i) = C.inputGate j := by
  have hex : ∃ j, C.label (σ.1 (C.inputGate i)) = GateLabel.input j :=
    (C.mem_Aut.1 σ.2).2.2.2 (C.inputGate i) |>.1 ⟨i, C.label_inputGate i⟩
  rcases hex with ⟨j, hj⟩
  exact ⟨j, C.eq_inputGate_of_label hj⟩

/-- Induced permutation on input variables `ι` by a circuit automorphism `σ : C.Aut`. -/
noncomputable def ModCircuit.actionPerm {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (σ : C.Aut) : Equiv.Perm ι where
  toFun i := Classical.choose (aut_input_map C σ i)
  invFun i := Classical.choose (aut_input_map C σ⁻¹ i)
  left_inv i := by
    apply C.inputGate_injective
    have h2 : σ.1 (C.inputGate i) = C.inputGate (Classical.choose (aut_input_map C σ i)) :=
      Classical.choose_spec (aut_input_map C σ i)
    have h1 : (σ⁻¹).1 (C.inputGate (Classical.choose (aut_input_map C σ i))) =
        C.inputGate (Classical.choose (aut_input_map C σ⁻¹
          (Classical.choose (aut_input_map C σ i)))) :=
      Classical.choose_spec (aut_input_map C σ⁻¹ (Classical.choose (aut_input_map C σ i)))
    change C.inputGate (Classical.choose (aut_input_map C σ⁻¹
      (Classical.choose (aut_input_map C σ i)))) = C.inputGate i
    rw [← h1, ← h2]
    change (σ.1⁻¹ * σ.1) (C.inputGate i) = C.inputGate i
    simp
  right_inv i := by
    apply C.inputGate_injective
    have h2 : (σ⁻¹).1 (C.inputGate i) =
        C.inputGate (Classical.choose (aut_input_map C σ⁻¹ i)) :=
      Classical.choose_spec (aut_input_map C σ⁻¹ i)
    have h1 : σ.1 (C.inputGate (Classical.choose (aut_input_map C σ⁻¹ i))) =
        C.inputGate (Classical.choose (aut_input_map C σ
          (Classical.choose (aut_input_map C σ⁻¹ i)))) :=
      Classical.choose_spec (aut_input_map C σ (Classical.choose (aut_input_map C σ⁻¹ i)))
    change C.inputGate (Classical.choose (aut_input_map C σ
      (Classical.choose (aut_input_map C σ⁻¹ i)))) = C.inputGate i
    rw [← h1, ← h2]
    change (σ.1 * σ.1⁻¹) (C.inputGate i) = C.inputGate i
    simp

/-- Homomorphism `C.Aut →* Equiv.Perm ι` recording the induced action on input variables. -/
noncomputable def ModCircuit.actionHom {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι) :
    C.Aut →* Equiv.Perm ι where
  toFun := C.actionPerm
  map_one' := by
    ext i
    apply C.inputGate_injective
    have h := Classical.choose_spec (aut_input_map C 1 i)
    exact h.symm
  map_mul' σ₁ σ₂ := by
    ext i
    apply C.inputGate_injective
    have h12 : (σ₁ * σ₂).1 (C.inputGate i) = C.inputGate (C.actionPerm (σ₁ * σ₂) i) :=
      Classical.choose_spec (aut_input_map C (σ₁ * σ₂) i)
    have h2 : σ₂.1 (C.inputGate i) = C.inputGate (C.actionPerm σ₂ i) :=
      Classical.choose_spec (aut_input_map C σ₂ i)
    have h1 : σ₁.1 (C.inputGate (C.actionPerm σ₂ i)) =
        C.inputGate (C.actionPerm σ₁ (C.actionPerm σ₂ i)) :=
      Classical.choose_spec (aut_input_map C σ₁ (C.actionPerm σ₂ i))
    change C.inputGate (C.actionPerm (σ₁ * σ₂) i) =
      C.inputGate (C.actionPerm σ₁ (C.actionPerm σ₂ i))
    rw [← h12, ← h1, ← h2]
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply]

theorem ModCircuit.actionHom_inputGate {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (σ : C.Aut) (i : ι) :
    σ.1 (C.inputGate i) = C.inputGate (C.actionHom σ i) :=
  Classical.choose_spec (aut_input_map C σ i)

theorem ModCircuit.actionHom_apply_of_label {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (σ : C.Aut) {g : Fin C.numGates} {i : ι} (hg : C.label g = GateLabel.input i) :
    C.label (σ.1 g) = GateLabel.input (C.actionHom σ i) := by
  have heq : g = C.inputGate i := C.eq_inputGate_of_label hg
  rw [heq, C.actionHom_inputGate, C.label_inputGate]

/-- `C` is `Γ`-symmetric if every permutation `π ∈ Γ` extends to an automorphism of `C`. -/
@[expose] def ModCircuit.IsSymmetric {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (Γ : Subgroup (Equiv.Perm ι)) : Prop :=
  Γ ≤ C.actionHom.range

/-- `C` is rigid if no nontrivial automorphism of `C` fixes all input gates (equivalently,
`C.actionHom` is injective). -/
@[expose] def ModCircuit.IsRigid {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι) : Prop :=
  Function.Injective C.actionHom

theorem ModCircuit.gateDepth_aut {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (σ : C.Aut) (g : Fin C.numGates) : C.gateDepth (σ.1 g) = C.gateDepth g := by
  suffices h : ∀ (r : ℕ) (g : Fin C.numGates), C.rank g ≤ r →
      C.gateDepth (σ.1 g) = C.gateDepth g from h (C.rank g) g le_rfl
  intro r
  induction r with
  | zero =>
    intro g hrank
    have hno : ∀ u, C.wireMult u g = 0 := fun u => by
      by_contra hne
      have hlt := C.rank_lt_of_wire u g (Nat.pos_of_ne_zero hne)
      omega
    have hno' : ∀ v, C.wireMult v (σ.1 g) = 0 := fun v => by
      have hw := (C.mem_Aut.1 σ.2).2.1 (σ.1⁻¹ v) g
      have hinv : σ.1 (σ.1⁻¹ v) = v := Equiv.apply_symm_apply σ.1 v
      rw [hinv] at hw
      rw [hw, hno]
    rw [C.gateDepth_eq_sup (σ.1 g), C.gateDepth_eq_sup g]
    simp [hno, hno']
  | succ r ih =>
    intro g hrank
    rw [C.gateDepth_eq_sup (σ.1 g), C.gateDepth_eq_sup g]
    apply le_antisymm
    · refine Finset.sup_le fun v _ => ?_
      by_cases hw : 0 < C.wireMult v (σ.1 g)
      · have hw' : 0 < C.wireMult (σ.1⁻¹ v) g := by
          have h := (C.mem_Aut.1 σ.2).2.1 (σ.1⁻¹ v) g
          have hinv : σ.1 (σ.1⁻¹ v) = v := Equiv.apply_symm_apply σ.1 v
          rw [hinv] at h
          rwa [← h]
        have hlt := C.rank_lt_of_wire (σ.1⁻¹ v) g hw'
        have ihu := ih (σ.1⁻¹ v) (by omega)
        have hinv : σ.1 (σ.1⁻¹ v) = v := Equiv.apply_symm_apply σ.1 v
        rw [hinv] at ihu
        simp only [hw, ↓reduceIte, ihu]
        have hle := Finset.le_sup (f := fun u =>
          if 0 < C.wireMult u g then C.gateDepth u + 1 else 0) (Finset.mem_univ (σ.1⁻¹ v))
        simp only [hw', ↓reduceIte] at hle
        exact hle
      · simp [hw]
    · refine Finset.sup_le fun u _ => ?_
      by_cases hw : 0 < C.wireMult u g
      · have hlt := C.rank_lt_of_wire u g hw
        have ihu := ih u (by omega)
        have hw' : 0 < C.wireMult (σ.1 u) (σ.1 g) := by
          rwa [(C.mem_Aut.1 σ.2).2.1 u g]
        simp only [hw, ↓reduceIte, ← ihu]
        have hle := Finset.le_sup (f := fun v =>
          if 0 < C.wireMult v (σ.1 g) then C.gateDepth v + 1 else 0) (Finset.mem_univ (σ.1 u))
        simpa [hw'] using hle
      · simp [hw]

/-- **Lemma 4**: For any gate `g` and circuit automorphism `σ ∈ C.Aut`, evaluating `σ(g)` on
the permuted assignment `x ∘ (actionHom σ)⁻¹` equals evaluating `g` on `x`. -/
theorem lemma_4_evalGate_aut {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (σ : C.Aut) (x : ι → Bool) (g : Fin C.numGates) :
    C.evalGate x g = C.evalGate (fun i => x ((C.actionHom σ)⁻¹ i)) (σ.1 g) := by
  suffices h : ∀ (r : ℕ) (g : Fin C.numGates), C.rank g ≤ r →
      C.evalGate x g = C.evalGate (fun i => x ((C.actionHom σ)⁻¹ i)) (σ.1 g) from
    h (C.rank g) g le_rfl
  intro r
  induction r with
  | zero =>
    intro g hrank
    cases hlab : C.label g with
    | input i =>
      have hlab' := C.actionHom_apply_of_label σ hlab
      rw [C.evalGate_input x hlab, C.evalGate_input _ hlab']
      simp
    | mod R =>
      have hlab' := (C.mem_Aut.1 σ.2).2.2.1 g R hlab
      have hno : ∀ u, C.wireMult u g = 0 := fun u => by
        by_contra hne
        have hlt := C.rank_lt_of_wire u g (Nat.pos_of_ne_zero hne)
        omega
      have hno' : ∀ v, C.wireMult v (σ.1 g) = 0 := fun v => by
        have hw := (C.mem_Aut.1 σ.2).2.1 (σ.1⁻¹ v) g
        have hinv : σ.1 (σ.1⁻¹ v) = v := Equiv.apply_symm_apply σ.1 v
        rw [hinv] at hw
        rw [hw, hno]
      rw [C.evalGate_mod x hlab, C.evalGate_mod _ hlab']
      simp [hno, hno']
  | succ r ih =>
    intro g hrank
    cases hlab : C.label g with
    | input i =>
      have hlab' := C.actionHom_apply_of_label σ hlab
      rw [C.evalGate_input x hlab, C.evalGate_input _ hlab']
      simp
    | mod R =>
      have hlab' := (C.mem_Aut.1 σ.2).2.2.1 g R hlab
      rw [C.evalGate_mod x hlab, C.evalGate_mod _ hlab']
      have hsum := Fintype.sum_equiv σ.1
        (fun u => C.wireMult u g * if C.evalGate x u then 1 else 0)
        (fun v => C.wireMult v (σ.1 g) *
          if C.evalGate (fun i => x ((C.actionHom σ)⁻¹ i)) v then 1 else 0)
        (fun u => by
          rw [(C.mem_Aut.1 σ.2).2.1 u g]
          by_cases hw : C.wireMult u g = 0
          · simp [hw]
          · have hlt := C.rank_lt_of_wire u g (Nat.pos_of_ne_zero hw)
            rw [ih u (by omega)])
      have hcast : ((∑ u : Fin C.numGates, C.wireMult u g * if C.evalGate x u then 1 else 0 : ℕ) :
          ZMod m) = ((∑ v : Fin C.numGates, C.wireMult v (σ.1 g) *
          if C.evalGate (fun i => x ((C.actionHom σ)⁻¹ i)) v then 1 else 0 : ℕ) : ZMod m) :=
        congrArg Nat.cast hsum
      rw [hcast]

/-- Variant of Lemma 4 applying `actionHom σ` directly on the input assignment. -/
theorem evalGate_aut_apply {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (σ : C.Aut) (x : ι → Bool) (g : Fin C.numGates) :
    C.evalGate x (σ.1 g) = C.evalGate (fun i => x (C.actionHom σ i)) g := by
  have h := lemma_4_evalGate_aut C σ (fun i => x (C.actionHom σ i)) g
  have h2 : (fun i => x (C.actionHom σ ((C.actionHom σ)⁻¹ i))) = x :=
    funext fun i => by simp
  rw [h2] at h
  exact h.symm

end Automorphisms

section RigidAction

/-- Canonical homomorphism `Γ →* C.Aut` for a `Γ`-symmetric rigid circuit `C`. -/
noncomputable def ModCircuit.symAutHom {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    {Γ : Subgroup (Equiv.Perm ι)} (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) :
    Γ →* C.Aut where
  toFun π := Classical.choose (hsym π.2)
  map_one' := hrig ((Classical.choose_spec (hsym (1 : Γ).2)).trans
    (by simp [map_one]))
  map_mul' π₁ π₂ := hrig ((Classical.choose_spec (hsym (π₁ * π₂).2)).trans (by
    rw [Subgroup.coe_mul, map_mul,
      Classical.choose_spec (hsym π₁.2), Classical.choose_spec (hsym π₂.2)]))

theorem ModCircuit.actionHom_symAutHom {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    {Γ : Subgroup (Equiv.Perm ι)} (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) (π : Γ) :
    C.actionHom (C.symAutHom hsym hrig π) = π.1 :=
  Classical.choose_spec (hsym π.2)

/-- Stabilizer subgroup of gate `g` in `Γ` for a `Γ`-symmetric rigid circuit. -/
@[expose] def ModCircuit.gateStab {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    {Γ : Subgroup (Equiv.Perm ι)} (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid)
    (g : Fin C.numGates) : Subgroup Γ where
  carrier := { π | (C.symAutHom hsym hrig π).1 g = g }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (C.symAutHom hsym hrig (a * b)).1 g = g
    rw [map_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, hb, ha]
  inv_mem' {a} ha := by
    change (C.symAutHom hsym hrig a⁻¹).1 g = g
    rw [map_inv, Subgroup.coe_inv]
    apply (C.symAutHom hsym hrig a).1.injective
    change (C.symAutHom hsym hrig a).1 ((C.symAutHom hsym hrig a).1⁻¹ g) =
      (C.symAutHom hsym hrig a).1 g
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    exact ha.symm

/-- `Γ`-orbit of gate `g` as a `Finset (Fin C.numGates)`. -/
@[expose] noncomputable def ModCircuit.gateOrbit {m : ℕ} {ι : Type*} [Fintype ι]
    (C : ModCircuit m ι) {Γ : Subgroup (Equiv.Perm ι)} (hsym : C.IsSymmetric Γ)
    (hrig : C.IsRigid) (g : Fin C.numGates) : Finset (Fin C.numGates) := by
  classical
  exact Finset.univ.filter (fun g' => ∃ π : Γ, (C.symAutHom hsym hrig π).1 g = g')

theorem ModCircuit.card_gateOrbit {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    {Γ : Subgroup (Equiv.Perm ι)} (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid)
    (g : Fin C.numGates) :
    (C.gateStab hsym hrig g).index = (C.gateOrbit hsym hrig g).card := by
  classical
  let φ : Γ ⧸ C.gateStab hsym hrig g → C.gateOrbit hsym hrig g :=
    Quotient.lift (fun π => ⟨(C.symAutHom hsym hrig π).1 g,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨π, rfl⟩⟩⟩)
      (fun π₁ π₂ h => by
        have hst : (C.symAutHom hsym hrig (π₁⁻¹ * π₂)).1 g = g :=
          QuotientGroup.leftRel_apply.mp h
        apply Subtype.ext
        rw [map_mul, map_inv] at hst
        have h' : (C.symAutHom hsym hrig π₁).1⁻¹ ((C.symAutHom hsym hrig π₂).1 g) = g := hst
        have h'' := congrArg (C.symAutHom hsym hrig π₁).1 h'
        simpa using h''.symm)
  have hbij : Function.Bijective φ := by
    constructor
    · intro q₁ q₂ heq
      induction q₁ using Quotient.inductionOn with
      | h π₁ =>
        induction q₂ using Quotient.inductionOn with
        | h π₂ =>
          apply Quotient.sound
          apply QuotientGroup.leftRel_apply.mpr
          change (C.symAutHom hsym hrig (π₁⁻¹ * π₂)).1 g = g
          rw [map_mul, map_inv]
          have hval : (C.symAutHom hsym hrig π₁).1 g = (C.symAutHom hsym hrig π₂).1 g :=
            congrArg Subtype.val heq
          change (C.symAutHom hsym hrig π₁).1⁻¹ ((C.symAutHom hsym hrig π₂).1 g) = g
          rw [← hval]
          simp
    · rintro ⟨g', hg'⟩
      rcases (Finset.mem_filter.1 hg').2 with ⟨π, rfl⟩
      exact ⟨Quotient.mk _ π, rfl⟩
  rw [Subgroup.index_eq_card, Nat.card_congr (Equiv.ofBijective φ hbij),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Maximum `Γ`-orbit size of any gate in `C`: `maxOrb_Γ(C) := max_{g ∈ V(C)} |Orb_Γ(g)|`. -/
@[expose] noncomputable def ModCircuit.maxOrb {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    {Γ : Subgroup (Equiv.Perm ι)} (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) : ℕ :=
  Finset.univ.sup (fun g => (C.gateOrbit hsym hrig g).card)

theorem ModCircuit.card_gateOrbit_le_maxOrb {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    {Γ : Subgroup (Equiv.Perm ι)} (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid)
    (g : Fin C.numGates) : (C.gateOrbit hsym hrig g).card ≤ C.maxOrb hsym hrig := by
  unfold ModCircuit.maxOrb
  exact Finset.le_sup (f := fun v => (C.gateOrbit hsym hrig v).card) (Finset.mem_univ g)

theorem ModCircuit.maxOrb_le_numGates {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    {Γ : Subgroup (Equiv.Perm ι)} (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) :
    C.maxOrb hsym hrig ≤ C.numGates := by
  refine Finset.sup_le fun g _ => ?_
  calc (C.gateOrbit hsym hrig g).card ≤ (Finset.univ : Finset (Fin C.numGates)).card :=
        Finset.card_le_univ _
    _ = C.numGates := Fintype.card_fin C.numGates

/-- Orbit of `g` under a subgroup `M ≤ Γ` in a `Γ`-symmetric rigid circuit. -/
@[expose] noncomputable def ModCircuit.subOrbit {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    {Γ : Subgroup (Equiv.Perm ι)} (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid)
    (M : Subgroup Γ) (g : Fin C.numGates) : Finset (Fin C.numGates) := by
  classical
  exact Finset.univ.filter (fun g' => ∃ π : M, (C.symAutHom hsym hrig π.1).1 g = g')

theorem ModCircuit.card_subOrbit {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    {Γ : Subgroup (Equiv.Perm ι)} (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid)
    (M : Subgroup Γ) (g : Fin C.numGates) :
    ((C.gateStab hsym hrig g).subgroupOf M).index = (C.subOrbit hsym hrig M g).card := by
  classical
  let φ : M ⧸ (C.gateStab hsym hrig g).subgroupOf M → C.subOrbit hsym hrig M g :=
    Quotient.lift (fun π => ⟨(C.symAutHom hsym hrig π.1).1 g,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨π, rfl⟩⟩⟩)
      (fun π₁ π₂ h => by
        have h' : (C.symAutHom hsym hrig (π₁⁻¹ * π₂).1).1 g = g :=
          QuotientGroup.leftRel_apply.mp h
        apply Subtype.ext
        rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv] at h'
        have h'' := congrArg (C.symAutHom hsym hrig π₁.1).1 h'
        simpa using h''.symm)
  have hbij : Function.Bijective φ := by
    constructor
    · intro q₁ q₂ heq
      induction q₁ using Quotient.inductionOn with
      | h π₁ =>
        induction q₂ using Quotient.inductionOn with
        | h π₂ =>
          apply Quotient.sound
          apply QuotientGroup.leftRel_apply.mpr
          change (C.symAutHom hsym hrig (π₁⁻¹ * π₂).1).1 g = g
          rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
          have hval : (C.symAutHom hsym hrig π₁.1).1 g = (C.symAutHom hsym hrig π₂.1).1 g :=
            congrArg Subtype.val heq
          change (C.symAutHom hsym hrig π₁.1).1⁻¹ ((C.symAutHom hsym hrig π₂.1).1 g) = g
          rw [← hval]
          simp
    · rintro ⟨g', hg'⟩
      rcases (Finset.mem_filter.1 hg').2 with ⟨π, rfl⟩
      exact ⟨Quotient.mk _ π, rfl⟩
  rw [Subgroup.index_eq_card, Nat.card_congr (Equiv.ofBijective φ hbij),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Maximum `M`-orbit size of any gate in `C` (`M ≤ Γ`). -/
@[expose] noncomputable def ModCircuit.maxSubOrb {m : ℕ} {ι : Type*} [Fintype ι]
    (C : ModCircuit m ι) {Γ : Subgroup (Equiv.Perm ι)} (hsym : C.IsSymmetric Γ)
    (hrig : C.IsRigid) (M : Subgroup Γ) : ℕ :=
  Finset.univ.sup (fun g => (C.subOrbit hsym hrig M g).card)

theorem ModCircuit.maxSubOrb_le_numGates {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    {Γ : Subgroup (Equiv.Perm ι)} (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid)
    (M : Subgroup Γ) : C.maxSubOrb hsym hrig M ≤ C.numGates := by
  refine Finset.sup_le fun g _ => ?_
  calc (C.subOrbit hsym hrig M g).card ≤ (Finset.univ : Finset (Fin C.numGates)).card :=
        Finset.card_le_univ _
    _ = C.numGates := Fintype.card_fin C.numGates

/-- Gate stabilizer viewed as a subgroup of `Equiv.Perm ι` when `C` is `⊤`-symmetric. -/
@[expose] def ModCircuit.fullGateStab {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid) (g : Fin C.numGates) :
    Subgroup (Equiv.Perm ι) :=
  (C.gateStab hsym hrig g).map (Subgroup.topEquiv.toMonoidHom)

theorem ModCircuit.fullGateStab_eq {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid) (g : Fin C.numGates) :
    C.fullGateStab hsym hrig g = (C.gateStab hsym hrig g).map (Subgroup.topEquiv.toMonoidHom) :=
  rfl

/-- **Definition 5(1)**: Unique minimal support `sup(g) ⊆ ι` of gate `g` in a `Sym_n`-symmetric
rigid circuit. -/
@[expose] noncomputable def ModCircuit.gateSupport {m : ℕ} {ι : Type*} [Fintype ι]
    (C : ModCircuit m ι) (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid)
    (g : Fin C.numGates) : Finset ι :=
  minSupport (C.fullGateStab hsym hrig g)

/-- Maximum support size `maxSup(C) := max_g |sup(g)|` for a `Sym_n`-symmetric rigid circuit. -/
@[expose] noncomputable def ModCircuit.maxSup {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid) : ℕ :=
  Finset.univ.sup (fun g => (C.gateSupport hsym hrig g).card)

/-- **Definition 5(2)**: Unique minimal `B`-support `sup_B(g) ⊆ B` of gate `g` in an
`Aut(T_n^k)`-symmetric rigid circuit. -/
@[expose] noncomputable def ModCircuit.gateBlockSupport {m h : ℕ} {k : Fin h → ℕ}
    (hk : ∀ i, 0 < k i) (C : ModCircuit m (TreeLeaves k)) (hsym : C.IsSymmetric (treeAut k))
    (hrig : C.IsRigid) (B : TreeBlock k) (g : Fin C.numGates) : Finset (Fin (k B.level)) :=
  minBlockSupport hk B (C.gateStab hsym hrig g)

/-- Maximum `B`-support size `maxSup_B(C) := max_g |sup_B(g)|`. -/
@[expose] noncomputable def ModCircuit.maxBlockSup {m h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (C : ModCircuit m (TreeLeaves k)) (hsym : C.IsSymmetric (treeAut k)) (hrig : C.IsRigid)
    (B : TreeBlock k) : ℕ :=
  Finset.univ.sup (fun g => (C.gateBlockSupport hk hsym hrig B g).card)

theorem ModCircuit.gateSupport_eq {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι)
    (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid) (g : Fin C.numGates) :
    C.gateSupport hsym hrig g = minSupport (C.fullGateStab hsym hrig g) :=
  rfl

theorem ModCircuit.gateBlockSupport_eq {m h : ℕ} {k : Fin h → ℕ} (hk : ∀ i, 0 < k i)
    (C : ModCircuit m (TreeLeaves k)) (hsym : C.IsSymmetric (treeAut k)) (hrig : C.IsRigid)
    (B : TreeBlock k) (g : Fin C.numGates) :
    C.gateBlockSupport hk hsym hrig B g = minBlockSupport hk B (C.gateStab hsym hrig g) :=
  rfl

theorem ModCircuit.card_gateSupport_le_maxSup {m : ℕ} {ι : Type*} [Fintype ι]
    (C : ModCircuit m ι) (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid) (g : Fin C.numGates) :
    (C.gateSupport hsym hrig g).card ≤ C.maxSup hsym hrig := by
  unfold ModCircuit.maxSup
  exact Finset.le_sup (f := fun v => (C.gateSupport hsym hrig v).card) (Finset.mem_univ g)

theorem ModCircuit.card_gateBlockSupport_le_maxBlockSup {m h : ℕ} {k : Fin h → ℕ}
    (hk : ∀ i, 0 < k i) (C : ModCircuit m (TreeLeaves k)) (hsym : C.IsSymmetric (treeAut k))
    (hrig : C.IsRigid) (B : TreeBlock k) (g : Fin C.numGates) :
    (C.gateBlockSupport hk hsym hrig B g).card ≤ C.maxBlockSup hk hsym hrig B := by
  unfold ModCircuit.maxBlockSup
  exact Finset.le_sup (f := fun v => (C.gateBlockSupport hk hsym hrig B v).card)
    (Finset.mem_univ g)

end RigidAction

section Rigidification

private lemma rigidifyStep_exists {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι) :
    ∃ C' : ModCircuit m ι, C'.numGates ≤ C.numGates ∧
      (¬ C.IsRigid → C'.numGates < C.numGates) ∧
      C'.numWires ≤ C.numWires ∧
      C'.depth ≤ C.depth ∧
      (∀ x, C'.eval x = C.eval x) ∧
      (∀ Γ, C.IsSymmetric Γ → C'.IsSymmetric Γ) := by
  classical
  let K : Subgroup (Equiv.Perm (Fin C.numGates)) := C.actionHom.ker.map C.Aut.subtype
  let s : Setoid (Fin C.numGates) := MulAction.orbitRel K (Fin C.numGates)
  let Q := Quotient s
  let : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let qMap : Fin C.numGates → Fin (Fintype.card Q) := fun g => e (Quotient.mk s g)
  let rep : Fin (Fintype.card Q) → Fin C.numGates := fun j => Quotient.out (e.symm j)
  have hrep_eq : ∀ j, qMap (rep j) = j := fun j => by
    dsimp only [qMap, rep]
    rw [Quotient.out_eq, e.apply_symm_apply]
  have hK_mem : ∀ σ : Equiv.Perm (Fin C.numGates),
      σ ∈ K ↔ ∃ σ₀ : C.Aut, σ₀.1 = σ ∧ C.actionHom σ₀ = 1 := fun σ => by
    simp only [K, Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype]
    exact ⟨fun ⟨σ₀, h₁, h₂⟩ => ⟨σ₀, h₂, h₁⟩, fun ⟨σ₀, h₁, h₂⟩ => ⟨σ₀, h₂, h₁⟩⟩
  have horb_rel : ∀ u v : Fin C.numGates,
      qMap u = qMap v ↔ ∃ σ₀ : C.Aut, C.actionHom σ₀ = 1 ∧ σ₀.1 u = v := by
    intro u v
    dsimp only [qMap]
    rw [e.apply_eq_iff_eq, Quotient.eq (r := s)]
    constructor
    · rintro ⟨σ, hσv⟩
      rcases (hK_mem σ.1).1 σ.2 with ⟨σ₀, hσ₀, hact⟩
      refine ⟨σ₀⁻¹, by simp [hact], ?_⟩
      have h1 : σ₀.1 v = u := hσ₀ ▸ hσv
      change σ₀.1⁻¹ u = v
      rw [← h1]
      simp
    · rintro ⟨σ₀, hact, hσu⟩
      have hmem : σ₀.1⁻¹ ∈ K := (hK_mem _).2 ⟨σ₀⁻¹, rfl, by simp [hact]⟩
      refine ⟨⟨σ₀.1⁻¹, hmem⟩, ?_⟩
      change σ₀.1⁻¹ v = u
      rw [← hσu]
      simp
  have hK_label_invar : ∀ (σ₀ : C.Aut), C.actionHom σ₀ = 1 →
      ∀ g : Fin C.numGates, C.label (σ₀.1 g) = C.label g := by
    intro σ₀ hact g
    cases hlab : C.label g with
    | input i =>
      have h1 := C.actionHom_apply_of_label σ₀ hlab
      rwa [hact, Equiv.Perm.one_apply] at h1
    | mod R => exact (C.mem_Aut.1 σ₀.2).2.2.1 g R hlab
  have hlabel_rep : ∀ g, C.label (rep (qMap g)) = C.label g := by
    intro g
    obtain ⟨σ₀, hact, hσg⟩ := (horb_rel (rep (qMap g)) g).1 (hrep_eq (qMap g))
    conv_rhs => rw [← hσg]
    exact (hK_label_invar σ₀ hact _).symm
  let C' : ModCircuit m ι :=
    { numGates := Fintype.card Q
      label := fun j => C.label (rep j)
      wireMult := fun j₁ j₂ =>
        ∑ u ∈ Finset.univ.filter (fun u => qMap u = j₁), C.wireMult u (rep j₂)
      rank := fun j => C.gateDepth (rep j)
      outputGate := qMap C.outputGate
      rank_lt_of_wire := by
        intro j₁ j₂ hw
        by_contra hle
        have hzero : ∀ u ∈ Finset.univ.filter (fun u => qMap u = j₁),
            C.wireMult u (rep j₂) = 0 := by
          intro u hu
          have hqu : qMap u = j₁ := (Finset.mem_filter.1 hu).2
          obtain ⟨σ₀, _, hσu⟩ := (horb_rel (rep j₁) u).1 ((hrep_eq j₁).trans hqu.symm)
          have hdepth : C.gateDepth u = C.gateDepth (rep j₁) := by
            rw [← hσu]
            exact C.gateDepth_aut σ₀ (rep j₁)
          by_contra hw_ne
          have hlt := C.gateDepth_lt_of_wire (Nat.pos_of_ne_zero hw_ne)
          omega
        rw [Finset.sum_eq_zero hzero] at hw
        exact Nat.lt_irrefl 0 hw
      input_no_wires := by
        intro j₁ j₂ i hj₂
        refine Finset.sum_eq_zero fun u _ => C.input_no_wires u (rep j₂) i hj₂
      input_unique := by
        intro i
        refine ⟨qMap (C.inputGate i), ?_, ?_⟩
        · change C.label (rep (qMap (C.inputGate i))) = GateLabel.input i
          rw [hlabel_rep, C.label_inputGate]
        · intro j hj
          have hgj : rep j = C.inputGate i := C.eq_inputGate_of_label hj
          rw [← hrep_eq j, hgj] }
  have hqMap_surj : Function.Surjective qMap := fun j => ⟨rep j, hrep_eq j⟩
  have hnum_le : C'.numGates ≤ C.numGates := by
    change Fintype.card Q ≤ C.numGates
    rw [← Fintype.card_fin (Fintype.card Q), ← Fintype.card_fin C.numGates]
    exact Fintype.card_le_of_surjective qMap hqMap_surj
  have hinj_rep : Function.Injective rep := fun j₁ j₂ h => by
    have := congrArg qMap h
    rwa [hrep_eq, hrep_eq] at this
  have hnum_lt : ¬ C.IsRigid → C'.numGates < C.numGates := by
    intro hnot
    change Fintype.card Q < C.numGates
    have hnot_inj : ¬ Function.Injective qMap := by
      intro hinj
      apply hnot
      intro σ₁ σ₂ heq
      have hact : C.actionHom (σ₁⁻¹ * σ₂) = 1 := by
        rw [map_mul, map_inv, heq, inv_mul_cancel]
      have hact_inv : C.actionHom (σ₁⁻¹ * σ₂)⁻¹ = 1 := by
        rw [map_inv, hact, inv_one]
      have hquot : ∀ g : Fin C.numGates, qMap ((σ₁⁻¹ * σ₂).1 g) = qMap g := fun g =>
        (horb_rel _ _).2 ⟨(σ₁⁻¹ * σ₂)⁻¹, hact_inv, by
          change (σ₁⁻¹ * σ₂).1⁻¹ ((σ₁⁻¹ * σ₂).1 g) = g; simp⟩
      have hfix : ∀ g, (σ₁⁻¹ * σ₂).1 g = g := fun g => hinj (hquot g)
      have h1 : σ₁⁻¹ * σ₂ = 1 := Subtype.ext (Equiv.Perm.ext hfix)
      exact eq_of_inv_mul_eq_one h1
    have hex_pair : ∃ u₀ v₀, u₀ ≠ v₀ ∧ qMap u₀ = qMap v₀ := by
      by_contra h
      apply hnot_inj
      intro u v huv
      by_contra hne
      exact h ⟨u, v, hne, huv⟩
    obtain ⟨u₀, v₀, huv_ne, huv_q⟩ := hex_pair
    let S_img : Finset (Fin C.numGates) := Finset.univ.image rep
    have hS_card : S_img.card = Fintype.card Q := by
      rw [Finset.card_image_of_injective _ hinj_rep, Finset.card_univ, Fintype.card_fin]
    have hnot_both : u₀ ∉ S_img ∨ v₀ ∉ S_img := by
      by_contra h
      push Not at h
      obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.1 h.1
      obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.1 h.2
      have heq_j : j₁ = j₂ := by
        rw [← hrep_eq j₁, hj₁, huv_q, ← hj₂, hrep_eq j₂]
      exact huv_ne (hj₁.symm.trans (congrArg rep heq_j |>.trans hj₂))
    have hss : S_img ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      rcases hnot_both with hu | hv
      · exact ⟨u₀, Finset.mem_univ u₀, hu⟩
      · exact ⟨v₀, Finset.mem_univ v₀, hv⟩
    have hlt := Finset.card_lt_card hss
    rwa [hS_card, Finset.card_univ, Fintype.card_fin] at hlt
  have hwireMult_conj : ∀ (σ₀ : C.Aut), C.actionHom σ₀ = 1 →
      ∀ (j₁ : Fin (Fintype.card Q)) (v : Fin C.numGates),
      ∑ u ∈ Finset.univ.filter (fun u => qMap u = j₁), C.wireMult u (σ₀.1 v) =
      ∑ u ∈ Finset.univ.filter (fun u => qMap u = j₁), C.wireMult u v := by
    intro σ₀ hact j₁ v
    refine Finset.sum_bij (fun u _ => σ₀.1⁻¹ u) ?_ ?_ ?_ ?_
    · intro u hu
      have hqu : qMap u = j₁ := (Finset.mem_filter.1 hu).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [← hqu]
      exact (horb_rel (σ₀.1⁻¹ u) u).2 ⟨σ₀, hact, by simp⟩
    · intro u₁ _ u₂ _ heq
      exact σ₀.1.symm.injective heq
    · intro w hw
      have hqw : qMap w = j₁ := (Finset.mem_filter.1 hw).2
      refine ⟨σ₀.1 w, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [← hqw]
      exact (horb_rel (σ₀.1 w) w).2 ⟨σ₀⁻¹, by simp [hact], by
        change σ₀.1⁻¹ (σ₀.1 w) = w; simp⟩
    · intro u _
      have hw := (C.mem_Aut.1 σ₀.2).2.1 (σ₀.1⁻¹ u) v
      have hinv : σ₀.1 (σ₀.1⁻¹ u) = u := Equiv.apply_symm_apply σ₀.1 u
      rw [hinv] at hw
      exact hw
  have hwireMult_rep : ∀ (j₁ : Fin (Fintype.card Q)) (v : Fin C.numGates),
      C'.wireMult j₁ (qMap v) =
      ∑ u ∈ Finset.univ.filter (fun u => qMap u = j₁), C.wireMult u v := by
    intro j₁ v
    obtain ⟨σ₀, hact, hσv⟩ := (horb_rel (rep (qMap v)) v).1 (hrep_eq (qMap v))
    change ∑ u ∈ Finset.univ.filter (fun u => qMap u = j₁), C.wireMult u (rep (qMap v)) = _
    conv_rhs => rw [← hσv]
    exact (hwireMult_conj σ₀ hact j₁ (rep (qMap v))).symm
  have hwires_le : C'.numWires ≤ C.numWires := by
    change (∑ j₁ : Fin (Fintype.card Q), ∑ j₂ : Fin (Fintype.card Q), C'.wireMult j₁ j₂) ≤
      ∑ u : Fin C.numGates, ∑ v : Fin C.numGates, C.wireMult u v
    rw [Finset.sum_comm]
    have hpart : ∀ j₂ : Fin (Fintype.card Q),
        ∑ j₁ : Fin (Fintype.card Q), C'.wireMult j₁ j₂ =
          ∑ u : Fin C.numGates, C.wireMult u (rep j₂) := by
      intro j₂
      change ∑ j₁ : Fin (Fintype.card Q),
        ∑ u ∈ Finset.univ.filter (fun u => qMap u = j₁), C.wireMult u (rep j₂) = _
      exact Finset.sum_fiberwise Finset.univ qMap (fun u => C.wireMult u (rep j₂))
    simp_rw [hpart]
    calc ∑ j₂ : Fin (Fintype.card Q), ∑ u : Fin C.numGates, C.wireMult u (rep j₂)
        = ∑ v ∈ Finset.univ.image rep, ∑ u : Fin C.numGates, C.wireMult u v :=
          (Finset.sum_image (f := fun v => ∑ u : Fin C.numGates, C.wireMult u v)
            (fun a _ b _ h => hinj_rep h)).symm
      _ ≤ (∑ v ∈ Finset.univ \ Finset.univ.image rep, ∑ u : Fin C.numGates, C.wireMult u v) +
            ∑ v ∈ Finset.univ.image rep, ∑ u : Fin C.numGates, C.wireMult u v :=
          Nat.le_add_left _ _
      _ = ∑ v : Fin C.numGates, ∑ u : Fin C.numGates, C.wireMult u v :=
          Finset.sum_sdiff (Finset.subset_univ _)
      _ = ∑ u : Fin C.numGates, ∑ v : Fin C.numGates, C.wireMult u v := Finset.sum_comm
  have hdepth_le_aux : ∀ g : Fin C.numGates, C'.gateDepth (qMap g) ≤ C.gateDepth g := by
    suffices h : ∀ (r : ℕ) (g : Fin C.numGates), C.gateDepth g ≤ r →
        C'.gateDepth (qMap g) ≤ C.gateDepth g from fun g => h (C.gateDepth g) g le_rfl
    intro r
    induction r with
    | zero =>
      intro g hg
      rw [C'.gateDepth_eq_sup (qMap g)]
      refine Finset.sup_le fun j₁ _ => ?_
      by_cases hw : 0 < C'.wireMult j₁ (qMap g)
      · rw [hwireMult_rep] at hw
        obtain ⟨u, _, hwu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw.ne'
        have hlt := C.gateDepth_lt_of_wire (Nat.pos_of_ne_zero hwu)
        omega
      · simp [show ¬ 0 < C'.wireMult j₁ (qMap g) by omega]
    | succ r ih =>
      intro g hg
      rw [C'.gateDepth_eq_sup (qMap g)]
      refine Finset.sup_le fun j₁ _ => ?_
      by_cases hw : 0 < C'.wireMult j₁ (qMap g)
      · have hw_pos : 0 < C'.wireMult j₁ (qMap g) := hw
        rw [hwireMult_rep] at hw
        obtain ⟨u, hu, hwu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw.ne'
        have hqu : qMap u = j₁ := (Finset.mem_filter.1 hu).2
        have hlt := C.gateDepth_lt_of_wire (Nat.pos_of_ne_zero hwu)
        have ihu := ih u (by omega)
        rw [hqu] at ihu
        simp only [hw_pos, ↓reduceIte]
        omega
      · simp [show ¬ 0 < C'.wireMult j₁ (qMap g) by omega]
  have hdepth_le : C'.depth ≤ C.depth := hdepth_le_aux C.outputGate
  have heval : ∀ g x, C'.evalGate x (qMap g) = C.evalGate x g := by
    intro g x
    suffices h : ∀ (r : ℕ) (g : Fin C.numGates), C.rank g ≤ r →
        C'.evalGate x (qMap g) = C.evalGate x g from h (C.rank g) g le_rfl
    intro r
    induction r with
    | zero =>
      intro g hrank
      cases hlab : C.label g with
      | input i =>
        obtain ⟨σ₀, hact, hσg⟩ := (horb_rel (rep (qMap g)) g).1 (hrep_eq (qMap g))
        have hlab' : C'.label (qMap g) = GateLabel.input i := by
          change C.label (rep (qMap g)) = GateLabel.input i
          have h1 := C.actionHom_apply_of_label σ₀⁻¹ hlab
          rw [map_inv, hact, inv_one, Equiv.Perm.one_apply] at h1
          have hinj : rep (qMap g) = (σ₀⁻¹).1 g := by
            apply σ₀.1.injective
            exact hσg.trans (σ₀.1.apply_symm_apply g).symm
          change C.label (rep (qMap g)) = _
          rw [hinj]; exact h1
        rw [C'.evalGate_input x hlab', C.evalGate_input x hlab]
      | mod R =>
        obtain ⟨σ₀, hact, hσg⟩ := (horb_rel (rep (qMap g)) g).1 (hrep_eq (qMap g))
        have hlab' : C'.label (qMap g) = GateLabel.mod R := by
          change C.label (rep (qMap g)) = GateLabel.mod R
          have h1 := (C.mem_Aut.1 σ₀⁻¹.2).2.2.1 g R hlab
          have hinj : rep (qMap g) = (σ₀⁻¹).1 g := by
            apply σ₀.1.injective
            exact hσg.trans (σ₀.1.apply_symm_apply g).symm
          rw [hinj]; exact h1
        have hno : ∀ u, C.wireMult u g = 0 := fun u => by
          by_contra hne
          have hlt := C.rank_lt_of_wire u g (Nat.pos_of_ne_zero hne)
          omega
        have hno' : ∀ j₁, C'.wireMult j₁ (qMap g) = 0 := fun j₁ => by
          rw [hwireMult_rep]
          exact Finset.sum_eq_zero fun u _ => hno u
        rw [C'.evalGate_mod x hlab', C.evalGate_mod x hlab]
        simp [hno, hno']
    | succ r ih =>
      intro g hrank
      cases hlab : C.label g with
      | input i =>
        obtain ⟨σ₀, hact, hσg⟩ := (horb_rel (rep (qMap g)) g).1 (hrep_eq (qMap g))
        have hlab' : C'.label (qMap g) = GateLabel.input i := by
          change C.label (rep (qMap g)) = GateLabel.input i
          have h1 := C.actionHom_apply_of_label σ₀⁻¹ hlab
          rw [map_inv, hact, inv_one, Equiv.Perm.one_apply] at h1
          have hinj : rep (qMap g) = (σ₀⁻¹).1 g := by
            apply σ₀.1.injective
            exact hσg.trans (σ₀.1.apply_symm_apply g).symm
          rw [hinj]; exact h1
        rw [C'.evalGate_input x hlab', C.evalGate_input x hlab]
      | mod R =>
        obtain ⟨σ₀, hact, hσg⟩ := (horb_rel (rep (qMap g)) g).1 (hrep_eq (qMap g))
        have hlab' : C'.label (qMap g) = GateLabel.mod R := by
          change C.label (rep (qMap g)) = GateLabel.mod R
          have h1 := (C.mem_Aut.1 σ₀⁻¹.2).2.2.1 g R hlab
          have hinj : rep (qMap g) = (σ₀⁻¹).1 g := by
            apply σ₀.1.injective
            exact hσg.trans (σ₀.1.apply_symm_apply g).symm
          rw [hinj]; exact h1
        rw [C'.evalGate_mod x hlab', C.evalGate_mod x hlab]
        have hsum_eq : ∑ j₁ : Fin (Fintype.card Q),
            C'.wireMult j₁ (qMap g) * (if C'.evalGate x j₁ then 1 else 0) =
            ∑ u : Fin C.numGates, C.wireMult u g * (if C.evalGate x u then 1 else 0) := by
          have hfib : ∀ j₁ : Fin (Fintype.card Q),
              C'.wireMult j₁ (qMap g) * (if C'.evalGate x j₁ then 1 else 0) =
              ∑ u ∈ Finset.univ.filter (fun u => qMap u = j₁),
                C.wireMult u g * (if C.evalGate x u then 1 else 0) := by
            intro j₁
            rw [hwireMult_rep, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u hu => ?_
            have hqu : qMap u = j₁ := (Finset.mem_filter.1 hu).2
            by_cases hw : C.wireMult u g = 0
            · simp [hw]
            · have hlt := C.rank_lt_of_wire u g (Nat.pos_of_ne_zero hw)
              rw [← hqu, ih u (by omega)]
          simp_rw [hfib]
          exact Finset.sum_fiberwise Finset.univ qMap
            (fun u => C.wireMult u g * if C.evalGate x u then 1 else 0)
        change decide ((↑(∑ j₁ : Fin (Fintype.card Q),
          C'.wireMult j₁ (qMap g) * if C'.evalGate x j₁ then 1 else 0) : ZMod m) ∈ R) = _
        rw [hsum_eq]
  have hsym_pres : ∀ Γ, C.IsSymmetric Γ → C'.IsSymmetric Γ := by
    intro Γ hsym π hπ
    obtain ⟨σ, hσ_act⟩ := hsym hπ
    let f' : Fin (Fintype.card Q) → Fin (Fintype.card Q) := fun j => qMap (σ.1 (rep j))
    have hf'_well : ∀ u, f' (qMap u) = qMap (σ.1 u) := fun u => by
      dsimp only [f']
      obtain ⟨τ, hτ_act, hτu⟩ := (horb_rel (rep (qMap u)) u).1 (hrep_eq (qMap u))
      refine (horb_rel _ _).2 ⟨σ * τ * σ⁻¹, by simp [hτ_act], ?_⟩
      change (σ.1 * τ.1 * σ.1⁻¹) (σ.1 (rep (qMap u))) = σ.1 u
      simp [Equiv.Perm.mul_apply, hτu]
    have hf'_inj : Function.Injective f' := fun j₁ j₂ h => by
      rw [← hrep_eq j₁, ← hrep_eq j₂, hf'_well, hf'_well] at h
      obtain ⟨τ, hτ_act, hτeq⟩ := (horb_rel _ _).1 h
      have hrel := (horb_rel (rep j₁) (rep j₂)).2 ⟨σ⁻¹ * τ * σ, by simp [hτ_act], by
        change σ.1⁻¹ (τ.1 (σ.1 (rep j₁))) = rep j₂
        rw [hτeq]; simp⟩
      rwa [hrep_eq, hrep_eq] at hrel
    let σ' : Equiv.Perm (Fin C'.numGates) := Equiv.ofBijective f'
      ((Fintype.bijective_iff_injective_and_card f').2 ⟨hf'_inj, rfl⟩)
    have hσ'_apply : ∀ g, σ' (qMap g) = qMap (σ.1 g) := fun g => hf'_well g
    have hσ'_aut : σ' ∈ C'.Aut := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · change σ' (qMap C.outputGate) = qMap C.outputGate
        rw [hσ'_apply, (C.mem_Aut.1 σ.2).1]
      · intro j₁ j₂
        rw [← hrep_eq j₂, hσ'_apply, hwireMult_rep, hwireMult_rep]
        refine Finset.sum_bij (fun u _ => σ.1⁻¹ u) ?_ ?_ ?_ ?_
        · intro u hu
          have hqu : qMap u = σ' j₁ := (Finset.mem_filter.1 hu).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          apply σ'.injective
          rw [hσ'_apply]
          have hinv : σ.1 (σ.1⁻¹ u) = u := Equiv.apply_symm_apply σ.1 u
          rw [hinv]
          exact hqu
        · intro u₁ _ u₂ _ h
          exact σ.1.symm.injective h
        · intro w hw
          have hqw : qMap w = j₁ := (Finset.mem_filter.1 hw).2
          refine ⟨σ.1 w, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          rw [← hσ'_apply w, hqw]
        · intro u _
          have hw := (C.mem_Aut.1 σ.2).2.1 (σ.1⁻¹ u) (rep j₂)
          have hinv : σ.1 (σ.1⁻¹ u) = u := Equiv.apply_symm_apply σ.1 u
          rw [hinv] at hw
          exact hw
      · intro j R hj
        have h1 : C.label (rep j) = GateLabel.mod R := hj
        have h2 : qMap (σ.1 (rep j)) = σ' j :=
          (hσ'_apply (rep j)).symm.trans (congrArg σ' (hrep_eq j))
        change C.label (rep (σ' j)) = GateLabel.mod R
        rw [← h2]
        obtain ⟨τ, _, hτeq⟩ := (horb_rel (rep (qMap (σ.1 (rep j)))) (σ.1 (rep j))).1 (hrep_eq _)
        have hlab_σ := (C.mem_Aut.1 σ.2).2.2.1 (rep j) R h1
        have hlab_τ := (C.mem_Aut.1 τ⁻¹.2).2.2.1 _ R hlab_σ
        have hinj : rep (qMap (σ.1 (rep j))) = (τ⁻¹).1 (σ.1 (rep j)) := by
          apply τ.1.injective
          exact hτeq.trans (τ.1.apply_symm_apply _).symm
        rw [← hinj] at hlab_τ
        exact hlab_τ
      · intro j
        change (∃ i, C.label (rep j) = GateLabel.input i) ↔
          (∃ i, C.label (rep (σ' j)) = GateLabel.input i)
        have h2 : qMap (σ.1 (rep j)) = σ' j :=
          (hσ'_apply (rep j)).symm.trans (congrArg σ' (hrep_eq j))
        constructor
        · rintro ⟨i, hi⟩
          refine ⟨C.actionHom σ i, ?_⟩
          have heq : rep j = C.inputGate i := C.eq_inputGate_of_label hi
          rw [← h2, heq, C.actionHom_inputGate]
          obtain ⟨τ, hτ_act, hτeq⟩ := (horb_rel (rep (qMap (C.inputGate (C.actionHom σ i))))
            (C.inputGate (C.actionHom σ i))).1 (hrep_eq _)
          have hinj : rep (qMap (C.inputGate (C.actionHom σ i))) =
              (τ⁻¹).1 (C.inputGate (C.actionHom σ i)) := by
            apply τ.1.injective
            exact hτeq.trans (τ.1.apply_symm_apply _).symm
          have h1 := C.actionHom_apply_of_label τ⁻¹ (C.label_inputGate (C.actionHom σ i))
          rw [map_inv, hτ_act, inv_one, Equiv.Perm.one_apply] at h1
          change C.label (rep (qMap (C.inputGate (C.actionHom σ i)))) = _
          rw [hinj]; exact h1
        · rintro ⟨i, hi⟩
          refine ⟨(C.actionHom σ)⁻¹ i, ?_⟩
          have hσ'_inv : rep (σ' j) = C.inputGate i := C.eq_inputGate_of_label hi
          obtain ⟨τ, hτ_act, hτeq⟩ := (horb_rel (rep (σ' j)) (σ.1 (rep j))).1
            ((hrep_eq _).trans h2.symm)
          rw [hσ'_inv] at hτeq
          have hτ_in : C.label (σ.1 (rep j)) = GateLabel.input i := by
            have h1 := C.actionHom_apply_of_label τ (C.label_inputGate i)
            rw [hτ_act, Equiv.Perm.one_apply] at h1
            rwa [← hτeq]
          have hlab_σ := (C.mem_Aut.1 σ.2).2.2.2 (rep j) |>.2 ⟨i, hτ_in⟩
          rcases hlab_σ with ⟨i₀, hi₀⟩
          have h1 := C.actionHom_apply_of_label σ hi₀
          rw [hτ_in] at h1
          have hieq : C.actionHom σ i₀ = i := GateLabel.input.inj h1.symm
          rw [← hieq]
          simpa using hi₀
    refine ⟨⟨σ', hσ'_aut⟩, ?_⟩
    ext i
    apply C'.inputGate_injective
    have h1 := C'.actionHom_inputGate ⟨σ', hσ'_aut⟩ i
    have hq_in : C'.inputGate i = qMap (C.inputGate i) := (C'.eq_inputGate_of_label (by
      change C.label (rep (qMap (C.inputGate i))) = GateLabel.input i
      obtain ⟨τ, hτ_act, hτeq⟩ := (horb_rel (rep (qMap (C.inputGate i))) (C.inputGate i)).1
        (hrep_eq _)
      have hτ_in := C.actionHom_apply_of_label τ⁻¹ (C.label_inputGate i)
      rw [map_inv, hτ_act, inv_one, Equiv.Perm.one_apply] at hτ_in
      have hinj : rep (qMap (C.inputGate i)) = (τ⁻¹).1 (C.inputGate i) := by
        apply τ.1.injective
        exact hτeq.trans (τ.1.apply_symm_apply _).symm
      change C.label (rep (qMap (C.inputGate i))) = _
      rw [hinj]; exact hτ_in)).symm
    have hq_π : C'.inputGate (π i) = qMap (C.inputGate (π i)) := (C'.eq_inputGate_of_label (by
      obtain ⟨τ, hτ_act, hτeq⟩ := (horb_rel (rep (qMap (C.inputGate (π i))))
        (C.inputGate (π i))).1 (hrep_eq _)
      have hτ_in := C.actionHom_apply_of_label τ⁻¹ (C.label_inputGate (π i))
      rw [map_inv, hτ_act, inv_one, Equiv.Perm.one_apply] at hτ_in
      have hinj : rep (qMap (C.inputGate (π i))) = (τ⁻¹).1 (C.inputGate (π i)) := by
        apply τ.1.injective
        exact hτeq.trans (τ.1.apply_symm_apply _).symm
      change C.label (rep (qMap (C.inputGate (π i)))) = _
      rw [hinj]; exact hτ_in)).symm
    rw [← h1, hq_in, hσ'_apply, C.actionHom_inputGate, hσ_act]
    exact hq_π.symm
  exact ⟨C', hnum_le, hnum_lt, hwires_le, hdepth_le, fun x => heval C.outputGate x, hsym_pres⟩

/-- **Lemma 25 (Rigidification)** (incorporating **Claims 26–28**): Any `Γ`-symmetric
`MOD_m`-circuit `C` can be transformed into a rigid `Γ`-symmetric `MOD_m`-circuit `C'`
computing the same Boolean function with `C'.numGates ≤ C.numGates`, `C'.size ≤ C.size`, and
`C'.depth ≤ C.depth`. -/
theorem lemma_25_rigidify {m : ℕ} {ι : Type*} [Fintype ι] {Γ : Subgroup (Equiv.Perm ι)}
    (C : ModCircuit m ι) (hsym : C.IsSymmetric Γ) :
    ∃ C' : ModCircuit m ι, C'.IsRigid ∧ C'.IsSymmetric Γ ∧
      (∀ x, C'.eval x = C.eval x) ∧ C'.numGates ≤ C.numGates ∧
      C'.size ≤ C.size ∧ C'.depth ≤ C.depth := by
  suffices h : ∀ (n : ℕ) (C : ModCircuit m ι), C.numGates ≤ n → C.IsSymmetric Γ →
      ∃ C' : ModCircuit m ι, C'.IsRigid ∧ C'.IsSymmetric Γ ∧
        (∀ x, C'.eval x = C.eval x) ∧ C'.numGates ≤ C.numGates ∧
        C'.size ≤ C.size ∧ C'.depth ≤ C.depth from h C.numGates C le_rfl hsym
  intro n
  induction n with
  | zero =>
    intro C hle hsym
    have hrig : C.IsRigid := fun σ₁ σ₂ _ => by
      ext g
      have := g.isLt
      omega
    exact ⟨C, hrig, hsym, fun _ => rfl, le_rfl, le_rfl, le_rfl⟩
  | succ n ih =>
    intro C hle hsym
    by_cases hrig : C.IsRigid
    · exact ⟨C, hrig, hsym, fun _ => rfl, le_rfl, le_rfl, le_rfl⟩
    · obtain ⟨C₁, hnum_le, hnum_lt, hwire_le, hdepth_le, heval, hsym'⟩ := rigidifyStep_exists C
      have hC₁_num : C₁.numGates ≤ n := by
        have hlt : C₁.numGates < C.numGates := hnum_lt hrig
        omega
      obtain ⟨C', hC'_rig, hC'_sym, hC'_eval, hC'_ng, hC'_sz, hC'_dp⟩ :=
        ih C₁ hC₁_num (hsym' Γ hsym)
      refine ⟨C', hC'_rig, hC'_sym, fun x => (hC'_eval x).trans (heval x),
        hC'_ng.trans hnum_le, ?_, hC'_dp.trans hdepth_le⟩
      exact hC'_sz.trans (Nat.add_le_add hnum_le hwire_le)

end Rigidification

end

end Papers.lipics_icalp_2026_187

