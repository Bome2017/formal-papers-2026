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
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Foundations.Data.BitString.Counter
public import Papers.arxiv_2608_19158.QuantumQuery
public import Papers.arxiv_2608_19158.QuantumRestrictions

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Layered Quantum Oracle Circuits and Exact Bridge to `ParallelQuantumAlg`

This module defines the variable-length oracle query encoding, layered quantum circuits
(`LayeredCircuit`), and layered quantum oracle circuits (`LayeredOracleCircuit`) used in Section 8
(`oracle-implications.tex`) of `arXiv:2608.19158`, together with an exact acceptance-probability
and degree-preserving bridge `LayeredOracleCircuit.toParallelQuantumAlg` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_19158.encodeQueryNat`, `decodeQueryNat`, `queryWordOfFin`, `oracleFinVec`:
  bijective encoding between `{1, ..., 2^(m+1) - 1}` and `{w : List Bool // w.length ≤ m}`.
* `Papers.arxiv_2608_19158.LayeredCircuit`, `OracleLayer`, `LayeredOracleCircuit`: disjoint-wire
  layered quantum circuits and parallel coherent phase-oracle quantum circuits.
* `Papers.arxiv_2608_19158.LayeredOracleCircuit.toParallelQuantumAlg`: exact bridge to
  `ParallelQuantumAlg`.

## Main results

* `Papers.arxiv_2608_19158.LayeredOracleCircuit.toParallelQuantumAlg_acceptProb`: exact
  acceptance-probability agreement between `LayeredOracleCircuit` and `ParallelQuantumAlg`.
* `Papers.arxiv_2608_19158.LayeredOracleCircuit.acceptProb_mem_lowDegree`: degree-`2 d t`
  polynomial bound for any well-formed layered quantum oracle circuit.
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.Quantum Cslib.BitString Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Bijective Variable-Length Query Encoding -/

/-- Encode a binary string `w : List Bool` as a positive integer `lsbValue (w ++ [true])`,
mapping strings of length `≤ m` bijectively onto `{1, ..., 2 ^ (m + 1) - 1}`. -/
def encodeQueryNat (w : List Bool) : ℕ :=
  lsbValue (w ++ [true])

lemma encodeQueryNat_eq_add_pow (w : List Bool) :
    encodeQueryNat w = lsbValue w + 2 ^ w.length := by
  unfold encodeQueryNat
  induction w with
  | nil => simp [lsbValue]
  | cons b ws ih =>
    simp only [List.cons_append, lsbValue, List.length_cons, ih]
    cases b <;> simp [Bool.toNat] <;> ring

lemma two_pow_le_encodeQueryNat (w : List Bool) :
    2 ^ w.length ≤ encodeQueryNat w := by
  rw [encodeQueryNat_eq_add_pow]
  omega

lemma encodeQueryNat_pos (w : List Bool) : 1 ≤ encodeQueryNat w :=
  le_trans (Nat.one_le_pow w.length 2 two_pos) (two_pow_le_encodeQueryNat w)

lemma lsbValue_lt_two_pow (w : List Bool) : lsbValue w < 2 ^ w.length := by
  induction w with
  | nil => simp [lsbValue]
  | cons b ws ih =>
    simp only [lsbValue, List.length_cons, pow_succ]
    cases b <;> simp [Bool.toNat] <;> omega

lemma encodeQueryNat_lt_two_pow (w : List Bool) :
    encodeQueryNat w < 2 ^ (w.length + 1) := by
  rw [encodeQueryNat_eq_add_pow, pow_succ]
  have := lsbValue_lt_two_pow w
  omega

lemma encodeQueryNat_lt_of_length_le {w : List Bool} {m : ℕ} (h : w.length ≤ m) :
    encodeQueryNat w < 2 ^ (m + 1) :=
  lt_of_lt_of_le (encodeQueryNat_lt_two_pow w) (Nat.pow_le_pow_right two_pos (by omega))

/-- Decode a nonnegative integer into an optional binary string: `0 ↦ none`, `1 ↦ some []`,
and for `n ≥ 2`, strip the least significant bit recursively. -/
def decodeQueryNat : ℕ → Option (List Bool)
  | 0 => none
  | 1 => some []
  | n + 2 => (decodeQueryNat ((n + 2) / 2)).map fun ws ↦ decide ((n + 2) % 2 = 1) :: ws

lemma decodeQueryNat_encodeQueryNat (w : List Bool) :
    decodeQueryNat (encodeQueryNat w) = some w := by
  induction w with
  | nil => simp [encodeQueryNat, decodeQueryNat]
  | cons b ws ih =>
    have hpos : 1 ≤ encodeQueryNat ws := encodeQueryNat_pos ws
    have hstep : encodeQueryNat (b :: ws) = (if b then 1 else 0) + 2 * encodeQueryNat ws := by
      unfold encodeQueryNat
      simp only [List.cons_append, lsbValue]
      cases b <;> simp [Bool.toNat]
    have hge2 : 2 ≤ encodeQueryNat (b :: ws) := by
      rw [hstep]; cases b <;> omega
    obtain ⟨k, hk⟩ : ∃ k, encodeQueryNat (b :: ws) = k + 2 :=
      ⟨encodeQueryNat (b :: ws) - 2, by omega⟩
    rw [hk, decodeQueryNat, ← hk, hstep]
    have hdiv : ((if b then 1 else 0) + 2 * encodeQueryNat ws) / 2 = encodeQueryNat ws := by
      cases b
      · simp
      · simp; omega
    have hmod : decide (((if b then 1 else 0) + 2 * encodeQueryNat ws) % 2 = 1) = b := by
      cases b <;> simp
    rw [hdiv, ih]
    cases b <;> simp

lemma decodeQueryNat_isSome_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (decodeQueryNat n).isSome := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp [decodeQueryNat]
    | k + 2 =>
      rw [decodeQueryNat]
      have hsub := ih ((k + 2) / 2) (by omega) (by omega)
      rw [Option.isSome_map]
      exact hsub

lemma encodeQueryNat_decodeQueryNat {n : ℕ} {w : List Bool}
    (h : decodeQueryNat n = some w) : encodeQueryNat w = n := by
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    match n with
    | 0 => simp [decodeQueryNat] at h
    | 1 =>
      simp only [decodeQueryNat, Option.some.injEq] at h
      subst h; simp [encodeQueryNat]
    | k + 2 =>
      rw [decodeQueryNat, Option.map_eq_some_iff] at h
      obtain ⟨ws, hsub, rfl⟩ := h
      have hrec := ih ((k + 2) / 2) (by omega) hsub
      unfold encodeQueryNat at hrec ⊢
      simp only [List.cons_append, lsbValue]
      rw [hrec]
      by_cases hp : k % 2 = 1
      · simp [hp, Bool.toNat]; omega
      · simp [hp, Bool.toNat]; omega

lemma length_of_decodeQueryNat {n m : ℕ} {w : List Bool}
    (h : decodeQueryNat n = some w) (hn : n < 2 ^ (m + 1)) : w.length ≤ m := by
  have heq := encodeQueryNat_decodeQueryNat h
  have hpow := two_pow_le_encodeQueryNat w
  rw [heq] at hpow
  have hlt : 2 ^ w.length < 2 ^ (m + 1) := lt_of_le_of_lt hpow hn
  have hwl : w.length < m + 1 := (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt
  omega

/-- Injectively map `i : Fin (2 ^ (m + 1) - 1)` to the unique query word `w` of length `≤ m`
with `encodeQueryNat w = i.val + 1`. -/
def queryWordOfFin (m : ℕ) (i : Fin (2 ^ (m + 1) - 1)) : List Bool :=
  (decodeQueryNat (i.val + 1)).get (decodeQueryNat_isSome_of_pos (by omega))

lemma decodeQueryNat_succ_eq_some (m : ℕ) (i : Fin (2 ^ (m + 1) - 1)) :
    decodeQueryNat (i.val + 1) = some (queryWordOfFin m i) := by
  unfold queryWordOfFin
  exact (Option.some_get _).symm

lemma encodeQueryNat_queryWordOfFin (m : ℕ) (i : Fin (2 ^ (m + 1) - 1)) :
    encodeQueryNat (queryWordOfFin m i) = i.val + 1 :=
  encodeQueryNat_decodeQueryNat (decodeQueryNat_succ_eq_some m i)

lemma length_queryWordOfFin_le (m : ℕ) (i : Fin (2 ^ (m + 1) - 1)) :
    (queryWordOfFin m i).length ≤ m := by
  have h2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 two_pos
  exact length_of_decodeQueryNat (decodeQueryNat_succ_eq_some m i) (by omega)

lemma queryWordOfFin_injective (m : ℕ) : Function.Injective (queryWordOfFin m) := by
  intro i j hij
  have h := congrArg encodeQueryNat hij
  rw [encodeQueryNat_queryWordOfFin, encodeQueryNat_queryWordOfFin] at h
  exact Fin.ext (by omega)

/-- Embedding `Fin (2 ^ (m + 1) - 1) ↪ List Bool` enumerating all binary words of length `≤ m`. -/
def queryWordEmb (m : ℕ) : Fin (2 ^ (m + 1) - 1) ↪ List Bool :=
  ⟨queryWordOfFin m, queryWordOfFin_injective m⟩

lemma queryWordEmb_apply (m : ℕ) (i : Fin (2 ^ (m + 1) - 1)) :
    queryWordEmb m i = queryWordOfFin m i := by
  unfold queryWordEmb; rfl

/-- An oracle is a Boolean function on all finite binary strings. -/
abbrev Oracle := List Bool → Bool

/-- Project an oracle `O : List Bool → Bool` to its finite truth table on words of length `≤ m`,
indexed by `Fin (2 ^ (m + 1) - 1)`. -/
def oracleFinVec (m : ℕ) (O : Oracle) : Fin (2 ^ (m + 1) - 1) → Bool :=
  fun i ↦ O (queryWordOfFin m i)

lemma oracleFinVec_apply (m : ℕ) (O : Oracle) (i : Fin (2 ^ (m + 1) - 1)) :
    oracleFinVec m O i = O (queryWordOfFin m i) := by
  unfold oracleFinVec; rfl

/-! ### Part 2: Layered Quantum Circuits and Layered Quantum Oracle Circuits -/

/-- All wires touched by a `GateCode`: target followed by controls. -/
def gateCodeWires (g : GateCode) : List ℕ :=
  g.2.1 :: g.2.2

@[simp]
lemma gateCodeWires_eq (g : GateCode) : gateCodeWires g = g.2.1 :: g.2.2 := by
  unfold gateCodeWires; rfl

/-- A layer of elementary gates is well formed on `W` qubits when every gate is well formed on `W`
qubits and all gates in the layer act on pairwise disjoint qubits. -/
def WellFormedGateLayer (W : ℕ) (gs : List GateCode) : Prop :=
  (∀ g ∈ gs, g.WellFormed W) ∧ (gs.flatMap gateCodeWires).Nodup

lemma wellFormedGateLayer_iff (W : ℕ) (gs : List GateCode) :
    WellFormedGateLayer W gs ↔
      (∀ g ∈ gs, g.WellFormed W) ∧ (gs.flatMap gateCodeWires).Nodup := by
  unfold WellFormedGateLayer; rfl

/-- A layered quantum circuit over `{H, NOT, CNOT, Toffoli}` with explicit parallel depth. -/
structure LayeredCircuit where
  /-- Total number of active qubits. -/
  width : ℕ
  /-- Parallel layers of elementary gates on pairwise disjoint wires. -/
  layers : List (List GateCode)
  deriving DecidableEq

/-- Encoding of a `LayeredCircuit` for polynomial-time uniform generation. -/
enc_structure encLayeredCircuit : LayeredCircuit where
  width : encUnary, layers : (encList (encList encGateCode))

namespace LayeredCircuit

/-- Parallel depth (number of gate layers) of a `LayeredCircuit`. -/
def depth (C : LayeredCircuit) : ℕ := C.layers.length

lemma depth_eq (C : LayeredCircuit) : C.depth = C.layers.length := by
  unfold depth; rfl

/-- Flattened gate list obtained by executing layers in order. -/
def toCodes (C : LayeredCircuit) : List GateCode := C.layers.flatten

lemma toCodes_eq (C : LayeredCircuit) : C.toCodes = C.layers.flatten := by
  unfold toCodes; rfl

/-- Well-formedness of a `LayeredCircuit` on `n`-bit inputs. -/
def WellFormed (n : ℕ) (C : LayeredCircuit) : Prop :=
  n ≤ C.width ∧ 0 < C.width ∧ ∀ layer ∈ C.layers, WellFormedGateLayer C.width layer

lemma wellFormed_iff (n : ℕ) (C : LayeredCircuit) :
    C.WellFormed n ↔
      n ≤ C.width ∧ 0 < C.width ∧ ∀ layer ∈ C.layers, WellFormedGateLayer C.width layer := by
  unfold WellFormed; rfl

/-- Acceptance probability of a `LayeredCircuit` on input `x`. -/
noncomputable def acceptProb (C : LayeredCircuit) (x : List Bool) : ℝ :=
  Cslib.Quantum.acceptProb C.width C.toCodes x

lemma acceptProb_eq (C : LayeredCircuit) (x : List Bool) :
    C.acceptProb x = Cslib.Quantum.acceptProb C.width C.layers.flatten x := by
  unfold acceptProb toCodes; rfl

lemma acceptProb_nonneg (C : LayeredCircuit) (x : List Bool) : 0 ≤ C.acceptProb x :=
  Cslib.Quantum.acceptProb_nonneg _ _ _

lemma acceptProb_le_one (C : LayeredCircuit) (x : List Bool) : C.acceptProb x ≤ 1 :=
  Cslib.Quantum.acceptProb_le_one _ _ _

lemma wellFormed_toCodes {n : ℕ} {C : LayeredCircuit} (hC : C.WellFormed n) :
    ∀ g ∈ C.toCodes, g.WellFormed C.width := by
  intro g hg
  rw [toCodes, List.mem_flatten] at hg
  obtain ⟨layer, hlayer, hg'⟩ := hg
  exact (hC.2.2 layer hlayer).1 g hg'

end LayeredCircuit

/-- A single parallel coherent phase-oracle slot: `(queryWires, phaseWire)`, where `queryWires`
holds `m + 1` qubits encoding `Option {w : List Bool // w.length ≤ m}` in LSB-first binary. -/
abbrev OracleSlot := List ℕ × ℕ

/-- Encoding of an `OracleSlot`. -/
abbrev encOracleSlot : OracleSlot ↪ List Bool :=
  encPair (encList encUnary) encUnary

/-- A layer in a layered quantum oracle circuit: either a disjoint-wire elementary gate layer or a
parallel layer of disjoint coherent phase-oracle query slots. -/
inductive OracleLayer where
  /-- A parallel layer of elementary gates over `{H, NOT, CNOT, Toffoli}`. -/
  | gates (gs : List GateCode)
  /-- A parallel layer of coherent phase-oracle query slots. -/
  | query (slots : List OracleSlot)
  deriving DecidableEq

/-- Binary encoding of an `OracleLayer` (`false` + gate list, or `true` + slot list). -/
@[expose] def encOracleLayer : OracleLayer ↪ List Bool :=
  encOfEquiv
    { toFun := fun L ↦ match L with
        | .gates gs => Sum.inl gs
        | .query slots => Sum.inr slots
      invFun := fun s ↦ match s with
        | Sum.inl gs => .gates gs
        | Sum.inr slots => .query slots
      left_inv := fun L ↦ by cases L <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }
    (encSum (encList encGateCode) (encList encOracleSlot))

namespace OracleLayer

/-- Well-formedness of an `OracleLayer` on `W` qubits with query-length parameter `m`. -/
def WellFormed (W m : ℕ) : OracleLayer → Prop
  | .gates gs => WellFormedGateLayer W gs
  | .query slots =>
      (∀ s ∈ slots, s.1.length = m + 1) ∧
      (slots.flatMap fun s ↦ s.2 :: s.1).Nodup ∧
      (∀ s ∈ slots, ∀ q ∈ s.2 :: s.1, q < W)

lemma wellFormed_gates_iff (W m : ℕ) (gs : List GateCode) :
    WellFormed W m (.gates gs) ↔ WellFormedGateLayer W gs := by
  unfold WellFormed; rfl

lemma wellFormed_query_iff (W m : ℕ) (slots : List OracleSlot) :
    WellFormed W m (.query slots) ↔
      (∀ s ∈ slots, s.1.length = m + 1) ∧
      (slots.flatMap fun s ↦ s.2 :: s.1).Nodup ∧
      (∀ s ∈ slots, ∀ q ∈ s.2 :: s.1, q < W) := by
  unfold WellFormed; rfl

/-- Whether this layer is an oracle query layer. -/
def isQuery : OracleLayer → Bool
  | .gates _ => false
  | .query _ => true

@[simp]
lemma isQuery_gates (gs : List GateCode) : (OracleLayer.gates gs).isQuery = false := by
  unfold isQuery; rfl

@[simp]
lemma isQuery_query (slots : List OracleSlot) : (OracleLayer.query slots).isQuery = true := by
  unfold isQuery; rfl

/-- Phase factor contributed by one coherent phase-oracle slot `s = (qs, b)` on basis state `z`:
maps `|u, b⟩ ↦ (-1)^{b · O(w)} |u, b⟩` when `u = encodeQueryNat w`, and `+1` when `u = 0`. -/
def slotPhase {W : ℕ} (O : Oracle) (z : Fin W → Bool) (s : OracleSlot) : ℂ :=
  let u := lsbValue (s.1.map (readBit z))
  match decodeQueryNat u with
  | none => 1
  | some w => if readBit z s.2 && O w then (-1 : ℂ) else (1 : ℂ)

lemma slotPhase_eq {W : ℕ} (O : Oracle) (z : Fin W → Bool) (s : OracleSlot) :
    slotPhase O z s =
      match decodeQueryNat (lsbValue (s.1.map (readBit z))) with
      | none => 1
      | some w => if readBit z s.2 && O w then (-1 : ℂ) else (1 : ℂ) := by
  unfold slotPhase; rfl

lemma norm_slotPhase {W : ℕ} (O : Oracle) (z : Fin W → Bool) (s : OracleSlot) :
    ‖slotPhase O z s‖ = 1 := by
  dsimp only [slotPhase]
  cases decodeQueryNat (lsbValue (s.1.map (readBit z))) with
  | none => simp
  | some w => dsimp only; split_ifs <;> simp

/-- Product of phase factors over a list of parallel oracle slots. -/
def slotsPhase {W : ℕ} (O : Oracle) (z : Fin W → Bool) (slots : List OracleSlot) : ℂ :=
  (slots.map (slotPhase O z)).prod

lemma slotsPhase_eq {W : ℕ} (O : Oracle) (z : Fin W → Bool) (slots : List OracleSlot) :
    slotsPhase O z slots = (slots.map (slotPhase O z)).prod := by
  unfold slotsPhase; rfl

lemma norm_slotsPhase {W : ℕ} (O : Oracle) (z : Fin W → Bool) (slots : List OracleSlot) :
    ‖slotsPhase O z slots‖ = 1 := by
  unfold slotsPhase
  induction slots with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul, norm_slotPhase, one_mul, ih]

/-- Diagonal phase unitary on `Qubits W` acting by `slotsPhase O · slots`. -/
noncomputable def slotsPhaseIsometry (W : ℕ) (O : Oracle) (slots : List OracleSlot) :
    Qubits W →ₗᵢ[ℂ] Qubits W where
  toLinearMap :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun z ↦ slotsPhase O z slots * ψ.ofLp z
      map_add' := fun _ _ ↦ by ext z; simp [mul_add]
      map_smul' := fun c _ ↦ by
        ext z; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  norm_map' := fun ψ ↦ by
    have hsq : ‖WithLp.toLp 2 (fun z : Fin W → Bool ↦ slotsPhase O z slots * ψ.ofLp z)‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun z _ ↦ by simp [norm_slotsPhase]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma slotsPhaseIsometry_apply (W : ℕ) (O : Oracle) (slots : List OracleSlot)
    (ψ : Qubits W) (z : Fin W → Bool) :
    (slotsPhaseIsometry W O slots ψ).ofLp z = slotsPhase O z slots * ψ.ofLp z := by
  unfold slotsPhaseIsometry; rfl

/-- Linear isometry denoted by one `OracleLayer` on `W` qubits with oracle `O`. -/
noncomputable def eval (W : ℕ) (O : Oracle) : OracleLayer → (Qubits W →ₗᵢ[ℂ] Qubits W)
  | .gates gs => (Circuit.eval (Circuit.ofCodes W gs)).toLinearIsometry
  | .query slots => slotsPhaseIsometry W O slots

lemma eval_gates (W : ℕ) (O : Oracle) (gs : List GateCode) (ψ : Qubits W) :
    (OracleLayer.gates gs).eval W O ψ = Circuit.eval (Circuit.ofCodes W gs) ψ := by
  unfold eval; rfl

lemma eval_query (W : ℕ) (O : Oracle) (slots : List OracleSlot) (ψ : Qubits W) :
    (OracleLayer.query slots).eval W O ψ = slotsPhaseIsometry W O slots ψ := by
  unfold eval; rfl

end OracleLayer

/-- A layered quantum oracle circuit over `{H, NOT, CNOT, Toffoli}` and parallel coherent phase
oracle layers. -/
structure LayeredOracleCircuit where
  /-- Total number of active qubits. -/
  width : ℕ
  /-- Maximum binary string length queried by any oracle slot (`m + 1` query qubits per slot). -/
  queryWidth : ℕ
  /-- Sequence of gate layers and parallel oracle query layers. -/
  layers : List OracleLayer
  deriving DecidableEq

/-- Encoding of a `LayeredOracleCircuit` for uniform generation and classical simulation. -/
enc_structure encLayeredOracleCircuit : LayeredOracleCircuit where
  width : encUnary, queryWidth : encUnary, layers : (encList encOracleLayer)

namespace LayeredOracleCircuit

/-- Parallel depth (total number of layers, counting both gate and query layers). -/
def depth (C : LayeredOracleCircuit) : ℕ := C.layers.length

lemma depth_eq (C : LayeredOracleCircuit) : C.depth = C.layers.length := by
  unfold depth; rfl

/-- Number of oracle query rounds (layers of kind `.query`). -/
def queryRounds (C : LayeredOracleCircuit) : ℕ := C.layers.countP OracleLayer.isQuery

lemma queryRounds_eq (C : LayeredOracleCircuit) :
    C.queryRounds = C.layers.countP OracleLayer.isQuery := by
  unfold queryRounds; rfl

/-- Maximum number of parallel oracle slots in any single query layer. -/
def maxParallelSlots (C : LayeredOracleCircuit) : ℕ :=
  C.layers.foldl (fun acc L ↦ match L with
    | .gates _ => acc
    | .query slots => max acc slots.length) 0

lemma maxParallelSlots_eq (C : LayeredOracleCircuit) :
    C.maxParallelSlots =
      C.layers.foldl (fun acc L ↦ match L with
        | .gates _ => acc
        | .query slots => max acc slots.length) 0 := by
  unfold maxParallelSlots; rfl

/-- Total number of oracle query slots summed across all query layers. -/
def totalQuerySlots (C : LayeredOracleCircuit) : ℕ :=
  C.layers.foldl (fun acc L ↦ match L with
    | .gates _ => acc
    | .query slots => acc + slots.length) 0

/-- Well-formedness of a `LayeredOracleCircuit` on `n`-bit classical inputs. -/
def WellFormed (n : ℕ) (C : LayeredOracleCircuit) : Prop :=
  n ≤ C.width ∧ 0 < C.width ∧ ∀ L ∈ C.layers, L.WellFormed C.width C.queryWidth

lemma wellFormed_iff (n : ℕ) (C : LayeredOracleCircuit) :
    C.WellFormed n ↔
      n ≤ C.width ∧ 0 < C.width ∧ ∀ L ∈ C.layers, L.WellFormed C.width C.queryWidth := by
  unfold WellFormed; rfl

/-- Embed an oracle-free `LayeredCircuit` as a zero-query `LayeredOracleCircuit`. -/
def ofLayeredCircuit (C : LayeredCircuit) : LayeredOracleCircuit where
  width := C.width
  queryWidth := 0
  layers := C.layers.map OracleLayer.gates

/-- Embed an ordinary `Cslib.Quantum.UniformCircuitFamily` circuit `(width, gates)` as a
zero-query `LayeredOracleCircuit` (one gate per layer). -/
def ofGateCodes (width : ℕ) (gs : List GateCode) : LayeredOracleCircuit where
  width := width
  queryWidth := 0
  layers := gs.map fun g ↦ OracleLayer.gates [g]

/-- Execute a prefix of layers `ls` on an initial state `ψ`. -/
noncomputable def runLayers (W : ℕ) (O : Oracle) (ls : List OracleLayer) (ψ : Qubits W) :
    Qubits W :=
  ls.foldl (fun φ L ↦ L.eval W O φ) ψ

lemma runLayers_nil (W : ℕ) (O : Oracle) (ψ : Qubits W) :
    runLayers W O [] ψ = ψ := by
  unfold runLayers; rfl

lemma runLayers_cons (W : ℕ) (O : Oracle) (L : OracleLayer) (ls : List OracleLayer) (ψ : Qubits W) :
    runLayers W O (L :: ls) ψ = runLayers W O ls (L.eval W O ψ) := by
  unfold runLayers; rfl

lemma runLayers_append (W : ℕ) (O : Oracle) (ls₁ ls₂ : List OracleLayer) (ψ : Qubits W) :
    runLayers W O (ls₁ ++ ls₂) ψ = runLayers W O ls₂ (runLayers W O ls₁ ψ) :=
  List.foldl_append

lemma norm_runLayers (W : ℕ) (O : Oracle) (ls : List OracleLayer) (ψ : Qubits W) :
    ‖runLayers W O ls ψ‖ = ‖ψ‖ := by
  induction ls generalizing ψ with
  | nil => rfl
  | cons L ls ih => rw [runLayers_cons, ih, (L.eval W O).norm_map]

/-- Final quantum state of `C` on input `x` with oracle `O`. -/
noncomputable def run (C : LayeredOracleCircuit) (O : Oracle) (x : List Bool) : Qubits C.width :=
  runLayers C.width O C.layers (ket (inputState C.width x))

/-- Acceptance probability of `C` on input `x` with oracle `O` (measurement of qubit `0`). -/
noncomputable def acceptProb (C : LayeredOracleCircuit) (O : Oracle) (x : List Bool) : ℝ :=
  measureProb (C.run O x) (accepting C.width)

lemma acceptProb_eq (C : LayeredOracleCircuit) (O : Oracle) (x : List Bool) :
    C.acceptProb O x =
      measureProb (runLayers C.width O C.layers (ket (inputState C.width x)))
        (accepting C.width) := by
  unfold acceptProb run; rfl

lemma acceptProb_nonneg (C : LayeredOracleCircuit) (O : Oracle) (x : List Bool) :
    0 ≤ C.acceptProb O x :=
  measureProb_nonneg _ _

lemma acceptProb_le_one (C : LayeredOracleCircuit) (O : Oracle) (x : List Bool) :
    C.acceptProb O x ≤ 1 := by
  unfold acceptProb
  have hnorm : ‖C.run O x‖ = 1 := by
    rw [run, norm_runLayers, norm_ket]
  have hle := measureProb_le_measureProb_univ (C.run O x) (accepting C.width)
  have huniv : measureProb (C.run O x) Finset.univ = ‖C.run O x‖ ^ 2 := by
    rw [measureProb, EuclideanSpace.norm_sq_eq]
  rw [huniv, hnorm, one_pow] at hle
  exact hle

lemma acceptProb_ofLayeredCircuit (C : LayeredCircuit) (O : Oracle) (x : List Bool) :
    (ofLayeredCircuit C).acceptProb O x = C.acceptProb x := by
  have hrun : ∀ (ls : List (List GateCode)) (ψ : Qubits C.width),
      runLayers C.width O (ls.map OracleLayer.gates) ψ =
        Circuit.eval (Circuit.ofCodes C.width ls.flatten) ψ := by
    intro ls
    induction ls with
    | nil => intro ψ; simp [runLayers, Circuit.eval_nil]
    | cons gs rest ih =>
      intro ψ
      simp only [List.map_cons, runLayers_cons, OracleLayer.eval, List.flatten_cons,
        Circuit.ofCodes_append, Circuit.eval_append, ih]
      rfl
  unfold acceptProb LayeredCircuit.acceptProb Cslib.Quantum.acceptProb LayeredCircuit.toCodes
    ofLayeredCircuit run Circuit.run
  dsimp only
  rw [hrun C.layers (ket (inputState C.width x))]

lemma acceptProb_ofGateCodes (W : ℕ) (gs : List GateCode) (O : Oracle) (x : List Bool) :
    (ofGateCodes W gs).acceptProb O x = Cslib.Quantum.acceptProb W gs x := by
  have hrun : ∀ (hs : List GateCode) (ψ : Qubits W),
      runLayers W O (hs.map fun g ↦ OracleLayer.gates [g]) ψ =
        Circuit.eval (Circuit.ofCodes W hs) ψ := by
    intro hs
    induction hs with
    | nil => intro ψ; simp [runLayers, Circuit.eval_nil]
    | cons g rest ih =>
      intro ψ
      simp only [List.map_cons, runLayers_cons, OracleLayer.eval, ih]
      have hcat : Circuit.ofCodes W (g :: rest) =
          Circuit.ofCodes W [g] ++ Circuit.ofCodes W rest := by
        simpa using Circuit.ofCodes_append (m := W) [g] rest
      rw [hcat, Circuit.eval_append]
      rfl
  unfold acceptProb Cslib.Quantum.acceptProb ofGateCodes run Circuit.run
  dsimp only
  rw [hrun gs (ket (inputState W x))]

/-! #### Exact Bridge to `ParallelQuantumAlg` -/

/-- Split a layer list at its `.query` layers into:
`(segments, trailingGates)`, where each element of `segments` is `(preGates, slots)` representing
the elementary gate layers immediately preceding a `.query slots` layer. -/
def splitRounds :
    List OracleLayer → List (List (List GateCode) × List OracleSlot) × List (List GateCode)
  | [] => ([], [])
  | .gates gs :: rest =>
      let res := splitRounds rest
      match res.1 with
      | [] => ([], gs :: res.2)
      | (pre, slots) :: segs => ((gs :: pre, slots) :: segs, res.2)
  | .query slots :: rest =>
      let res := splitRounds rest
      (([], slots) :: res.1, res.2)

lemma splitRounds_nil : splitRounds [] = ([], []) := by
  unfold splitRounds; rfl

lemma splitRounds_cons_gates (gs : List GateCode) (rest : List OracleLayer) :
    splitRounds (.gates gs :: rest) =
      match (splitRounds rest).1 with
      | [] => ([], gs :: (splitRounds rest).2)
      | (pre, slots) :: segs => ((gs :: pre, slots) :: segs, (splitRounds rest).2) := by
  rw [splitRounds]; rfl

lemma splitRounds_cons_query (slots : List OracleSlot) (rest : List OracleLayer) :
    splitRounds (.query slots :: rest) =
      (([], slots) :: (splitRounds rest).1, (splitRounds rest).2) := by
  rw [splitRounds]

lemma length_splitRounds_fst (ls : List OracleLayer) :
    (splitRounds ls).1.length = ls.countP OracleLayer.isQuery := by
  induction ls with
  | nil => rfl
  | cons L rest ih =>
    cases L with
    | gates gs =>
      simp only [splitRounds, List.countP_cons, OracleLayer.isQuery, Bool.false_eq_true, ↓reduceIte]
      cases h : (splitRounds rest).1 with
      | nil => simpa [h] using ih
      | cons seg segs => simpa [h] using ih
    | query slots =>
      simp only [splitRounds, List.countP_cons, OracleLayer.isQuery, ↓reduceIte,
        List.length_cons, ih]

private lemma slots_length_le_max_aux (acc : ℕ) (ls : List OracleLayer) :
    acc ≤ ls.foldl (fun a L ↦ match L with | .gates _ => a | .query s => max a s.length) acc := by
  induction ls generalizing acc with
  | nil => exact le_rfl
  | cons L rest ih =>
    cases L with
    | gates gs => exact ih acc
    | query slots => exact le_trans (le_max_left _ _) (ih (max acc slots.length))

private lemma foldl_max_mono {a b : ℕ} (hab : a ≤ b) (ls : List OracleLayer) :
    ls.foldl (fun x L ↦ match L with | .gates _ => x | .query s => max x s.length) a ≤
    ls.foldl (fun x L ↦ match L with | .gates _ => x | .query s => max x s.length) b := by
  induction ls generalizing a b with
  | nil => exact hab
  | cons L rest ih =>
    cases L with
    | gates _ => exact ih hab
    | query s => exact ih (max_le_max_right s.length hab)

lemma mem_splitRounds_slots_length_le (ls : List OracleLayer)
    {seg : List (List GateCode) × List OracleSlot} (hseg : seg ∈ (splitRounds ls).1) :
    seg.2.length ≤
      ls.foldl (fun acc L ↦ match L with | .gates _ => acc | .query s => max acc s.length) 0 := by
  induction ls generalizing seg with
  | nil => simp [splitRounds] at hseg
  | cons L rest ih =>
    cases L with
    | gates gs =>
      simp only [splitRounds, List.foldl_cons] at hseg ⊢
      cases h : (splitRounds rest).1 with
      | nil => simp [h] at hseg
      | cons p ps =>
        rw [h] at hseg
        simp only [List.mem_cons] at hseg
        rcases hseg with rfl | hmem
        · exact ih (seg := p) (by rw [h]; exact List.mem_cons_self ..)
        · exact ih (by rw [h]; exact List.mem_cons_of_mem _ hmem)
    | query slots =>
      simp only [splitRounds, List.foldl_cons, Nat.zero_max] at hseg ⊢
      rcases List.mem_cons.mp hseg with rfl | hmem
      · exact slots_length_le_max_aux slots.length rest
      · exact le_trans (ih hmem) (foldl_max_mono (Nat.zero_le _) rest)

lemma mem_splitRounds_slots_wellFormed {W m : ℕ} {ls : List OracleLayer}
    (hls : ∀ L ∈ ls, L.WellFormed W m)
    {seg : List (List GateCode) × List OracleSlot} (hseg : seg ∈ (splitRounds ls).1) :
    OracleLayer.WellFormed W m (.query seg.2) := by
  induction ls generalizing seg with
  | nil => simp [splitRounds] at hseg
  | cons L rest ih =>
    have hrest : ∀ L' ∈ rest, L'.WellFormed W m := fun L' hL' ↦ hls L' (List.mem_cons_of_mem _ hL')
    cases L with
    | gates gs =>
      simp only [splitRounds] at hseg
      cases h : (splitRounds rest).1 with
      | nil => simp [h] at hseg
      | cons p ps =>
        rw [h] at hseg
        rcases List.mem_cons.mp hseg with rfl | hmem
        · exact ih hrest (seg := p) (by rw [h]; exact List.mem_cons_self ..)
        · exact ih hrest (by rw [h]; exact List.mem_cons_of_mem _ hmem)
    | query slots =>
      simp only [splitRounds] at hseg
      rcases List.mem_cons.mp hseg with rfl | hmem
      · exact hls (.query slots) (List.mem_cons_self ..)
      · exact ih hrest hmem

/-- Reconstruct layer execution from `splitRounds`: running `ls` equals sequentially running each
`(preGates, slots)` segment followed by the trailing gates. -/
noncomputable def runGateLists (W : ℕ) (gss : List (List GateCode)) : Qubits W →ₗᵢ[ℂ] Qubits W :=
  (Circuit.eval (Circuit.ofCodes W gss.flatten)).toLinearIsometry

lemma runGateLists_eq (W : ℕ) (gss : List (List GateCode)) (ψ : Qubits W) :
    runGateLists W gss ψ = Circuit.eval (Circuit.ofCodes W gss.flatten) ψ := by
  unfold runGateLists; rfl

lemma runLayers_eq_splitRounds (W : ℕ) (O : Oracle) (ls : List OracleLayer) (ψ : Qubits W) :
    runLayers W O ls ψ =
      runGateLists W (splitRounds ls).2
        ((splitRounds ls).1.foldl
          (fun φ seg ↦ OracleLayer.slotsPhaseIsometry W O seg.2 (runGateLists W seg.1 φ)) ψ) := by
  induction ls generalizing ψ with
  | nil =>
    simp [splitRounds, runLayers, runGateLists, Circuit.eval_nil]
  | cons L rest ih =>
    cases L with
    | gates gs =>
      rw [runLayers_cons, ih]
      simp only [splitRounds]
      cases h : (splitRounds rest).1 with
      | nil =>
        simp only [List.foldl_nil]
        change (Circuit.eval (Circuit.ofCodes W (splitRounds rest).2.flatten))
            ((Circuit.eval (Circuit.ofCodes W gs)) ψ) =
          (Circuit.eval (Circuit.ofCodes W (gs :: (splitRounds rest).2).flatten)) ψ
        rw [List.flatten_cons, Circuit.ofCodes_append, Circuit.eval_append]
      | cons seg segs =>
        simp only [List.foldl_cons]
        have hcomp : runGateLists W seg.1 ((OracleLayer.gates gs).eval W O ψ) =
            runGateLists W (gs :: seg.1) ψ := by
          change (Circuit.eval (Circuit.ofCodes W seg.1.flatten))
              ((Circuit.eval (Circuit.ofCodes W gs)) ψ) =
            (Circuit.eval (Circuit.ofCodes W (gs :: seg.1).flatten)) ψ
          rw [List.flatten_cons, Circuit.ofCodes_append, Circuit.eval_append]
        rw [hcomp]
    | query slots =>
      rw [runLayers_cons, ih]
      simp only [splitRounds, List.foldl_cons]
      have hnil : runGateLists W [] ψ = ψ := by
        change (Circuit.eval (Circuit.ofCodes W ([] : List (List GateCode)).flatten)) ψ = ψ
        simp [Circuit.eval_nil]
      rw [hnil]
      rfl

/-- Default no-query tuple `(none, false)` on all `t` slots. -/
def defaultQueryTuple (N t : ℕ) : QueryTuple N t :=
  fun _ ↦ (none, false)

/-- Query tuple extracted from basis state `z` by a parallel oracle layer `slots`. -/
def slotQueryTuple {W : ℕ} (m t : ℕ) (slots : List OracleSlot) (z : Fin W → Bool) :
    QueryTuple (2 ^ (m + 1) - 1) t :=
  fun j ↦
    match slots[j.val]? with
    | none => (none, false)
    | some s =>
        let u := lsbValue (s.1.map (readBit z))
        if h : 1 ≤ u ∧ u < 2 ^ (m + 1) then
          (some ⟨u - 1, by omega⟩, readBit z s.2)
        else (none, false)

lemma slotQueryTuple_apply {W : ℕ} (m t : ℕ) (slots : List OracleSlot) (z : Fin W → Bool)
    (j : Fin t) :
    slotQueryTuple m t slots z j =
      match slots[j.val]? with
      | none => (none, false)
      | some s =>
          let u := lsbValue (s.1.map (readBit z))
          if h : 1 ≤ u ∧ u < 2 ^ (m + 1) then
            (some ⟨u - 1, by omega⟩, readBit z s.2)
          else (none, false) := by
  unfold slotQueryTuple; rfl

lemma parallelPhase_slotQueryTuple {W m t : ℕ} (O : Oracle) (slots : List OracleSlot)
    (hlen : slots.length ≤ t) (hslot : ∀ s ∈ slots, s.1.length = m + 1) (z : Fin W → Bool) :
    parallelPhase (oracleFinVec m O) (slotQueryTuple m t slots z) =
      OracleLayer.slotsPhase O z slots := by
  rw [parallelPhase_eq_prod]
  unfold OracleLayer.slotsPhase
  have hsplit : ∀ (j : Fin t),
      (match (slotQueryTuple m t slots z j).1 with
        | none => (1 : ℂ)
        | some i =>
          if (slotQueryTuple m t slots z j).2 && oracleFinVec m O i then (-1 : ℂ) else 1) =
      match slots[j.val]? with
      | none => (1 : ℂ)
      | some s => OracleLayer.slotPhase O z s := by
    intro j
    unfold slotQueryTuple
    cases hs : slots[j.val]? with
    | none => rfl
    | some s =>
      have hs_mem : s ∈ slots := List.mem_of_getElem? hs
      have hslen : s.1.length = m + 1 := hslot s hs_mem
      dsimp only
      set u := lsbValue (s.1.map (readBit z))
      have hu_lt : u < 2 ^ (m + 1) := by
        have h := lsbValue_lt_two_pow (s.1.map (readBit z))
        rwa [List.length_map, hslen] at h
      by_cases hu0 : u = 0
      · simp [u, hu0, OracleLayer.slotPhase, decodeQueryNat]
      · have hpos : 1 ≤ u ∧ u < 2 ^ (m + 1) := ⟨by omega, hu_lt⟩
        have hdec : decodeQueryNat u = some (queryWordOfFin m ⟨u - 1, by omega⟩) := by
          have := decodeQueryNat_succ_eq_some m ⟨u - 1, by omega⟩
          rwa [Nat.sub_add_cancel hpos.1] at this
        simp [u, hpos, oracleFinVec, OracleLayer.slotPhase, hdec]
  trans (∏ j : Fin t, match slots[j.val]? with
    | none => (1 : ℂ)
    | some s => OracleLayer.slotPhase O z s)
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← hsplit j]
    cases (slotQueryTuple m t slots z j).1 <;> rfl
  have hprod : (∏ j : Fin t, match slots[j.val]? with
      | none => (1 : ℂ)
      | some s => OracleLayer.slotPhase O z s) =
      ∏ j : Fin slots.length, OracleLayer.slotPhase O z slots[j.val] := by
    rw [← Finset.prod_subset (s₁ := Finset.univ.filter (fun j : Fin t ↦ j.val < slots.length))
      (Finset.subset_univ _)]
    · symm
      refine Finset.prod_nbij (fun j : Fin slots.length ↦
        (⟨j.val, lt_of_lt_of_le j.isLt hlen⟩ : Fin t)) ?_ ?_ ?_ ?_
      · intro j _
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      · intro a _ b _ h
        exact Fin.ext (congrArg (Fin.val (n := t)) h)
      · intro j hj
        have hlt : j.val < slots.length := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
        exact ⟨⟨j.val, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro j _
        simp
    · intro j _ hj
      have hge : slots.length ≤ j.val := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj; exact hj
      simp [List.getElem?_eq_none hge]
  rw [hprod]
  clear hprod hsplit hlen hslot
  induction slots with
  | nil => simp
  | cons s ss ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, Fin.prod_univ_succ,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]

/-- Involutive unitary on `ParallelState N t (Fin W → Bool)` swapping `defaultQueryTuple` with
`slotQueryTuple m t slots z` on each `z`-slice. -/
noncomputable def embedSlotsIsometry (W m t : ℕ) (slots : List OracleSlot) :
    ParallelState (2 ^ (m + 1) - 1) t (Fin W → Bool) →ₗᵢ[ℂ]
      ParallelState (2 ^ (m + 1) - 1) t (Fin W → Bool) :=
  let σ : Equiv.Perm (QueryTuple (2 ^ (m + 1) - 1) t × (Fin W → Bool)) :=
    { toFun := fun p ↦ (Equiv.swap (defaultQueryTuple _ t) (slotQueryTuple m t slots p.2) p.1, p.2)
      invFun := fun p ↦ (Equiv.swap (defaultQueryTuple _ t) (slotQueryTuple m t slots p.2) p.1, p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  { toLinearMap :=
      { toFun := fun ψ ↦ WithLp.toLp 2 fun p ↦ ψ.ofLp (σ.symm p)
        map_add' := fun _ _ ↦ by ext p; rfl
        map_smul' := fun _ _ ↦ by ext p; rfl }
    norm_map' := fun ψ ↦ by
      have hsq : ‖WithLp.toLp 2 (fun p ↦ ψ.ofLp (σ.symm p))‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Equiv.sum_comp σ.symm (fun p ↦ ‖ψ.ofLp p‖ ^ 2)
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

lemma embedSlotsIsometry_apply (W m t : ℕ) (slots : List OracleSlot)
    (ψ : ParallelState (2 ^ (m + 1) - 1) t (Fin W → Bool))
    (q : QueryTuple (2 ^ (m + 1) - 1) t) (z : Fin W → Bool) :
    (embedSlotsIsometry W m t slots ψ).ofLp (q, z) =
      ψ.ofLp (Equiv.swap (defaultQueryTuple _ t) (slotQueryTuple m t slots z) q, z) := by
  unfold embedSlotsIsometry; rfl

/-- Embed a `Qubits W` state into `ParallelState N t (Fin W → Bool)` on the `defaultQueryTuple`
slice. -/
noncomputable def liftDefaultState (W N t : ℕ) (ψ : Qubits W) :
    ParallelState N t (Fin W → Bool) :=
  WithLp.toLp 2 fun p ↦ if p.1 = defaultQueryTuple N t then ψ.ofLp p.2 else 0

lemma liftDefaultState_apply (W N t : ℕ) (ψ : Qubits W)
    (q : QueryTuple N t) (z : Fin W → Bool) :
    (liftDefaultState W N t ψ).ofLp (q, z) =
      if q = defaultQueryTuple N t then ψ.ofLp z else 0 := by
  unfold liftDefaultState; rfl

lemma norm_liftDefaultState (W N t : ℕ) (ψ : Qubits W) :
    ‖liftDefaultState W N t ψ‖ = ‖ψ‖ := by
  have hsq : ‖liftDefaultState W N t ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (defaultQueryTuple N t)]
    · refine Finset.sum_congr rfl fun z _ ↦ by simp [liftDefaultState]
    · intro q _ hq
      exact Finset.sum_eq_zero fun z _ ↦ by simp [liftDefaultState, hq]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Lift a unitary `U` on `Qubits W` to `ParallelState N t (Fin W → Bool)` acting on the
second component (independently of the query register). -/
noncomputable def liftWorkIsometry (W N t : ℕ) (U : Qubits W →ₗᵢ[ℂ] Qubits W) :
    ParallelState N t (Fin W → Bool) →ₗᵢ[ℂ] ParallelState N t (Fin W → Bool) :=
  blockDiagIsometry U

lemma liftWorkIsometry_liftDefault (W N t : ℕ) (U : Qubits W →ₗᵢ[ℂ] Qubits W) (ψ : Qubits W) :
    liftWorkIsometry W N t U (liftDefaultState W N t ψ) = liftDefaultState W N t (U ψ) := by
  ext ⟨q, z⟩
  rw [liftWorkIsometry, blockDiagIsometry_apply]
  change (U (WithLp.toLp 2 fun w ↦ if q = defaultQueryTuple N t then ψ.ofLp w else 0)).ofLp z =
    if q = defaultQueryTuple N t then (U ψ).ofLp z else 0
  by_cases hq : q = defaultQueryTuple N t
  · simp only [hq, ↓reduceIte]
  · simp only [hq, ↓reduceIte]
    have hzero : (WithLp.toLp 2 fun _ : Fin W → Bool ↦ (0 : ℂ)) = 0 := rfl
    rw [hzero, map_zero]
    rfl

lemma embed_oracle_embed_liftDefault {W m t : ℕ} (O : Oracle) (slots : List OracleSlot)
    (hlen : slots.length ≤ t) (hslot : ∀ s ∈ slots, s.1.length = m + 1) (ψ : Qubits W) :
    embedSlotsIsometry W m t slots
      (parallelPhaseOracle (oracleFinVec m O)
        (embedSlotsIsometry W m t slots (liftDefaultState W (2 ^ (m + 1) - 1) t ψ))) =
    liftDefaultState W (2 ^ (m + 1) - 1) t (OracleLayer.slotsPhaseIsometry W O slots ψ) := by
  ext ⟨q, z⟩
  rw [embedSlotsIsometry_apply, parallelPhaseOracle_apply, embedSlotsIsometry_apply,
    Equiv.swap_apply_self]
  by_cases hq : q = defaultQueryTuple _ t
  · subst hq
    simp only [Equiv.swap_apply_left, liftDefaultState, ↓reduceIte]
    rw [parallelPhase_slotQueryTuple O slots hlen hslot z]
    rfl
  · simp [liftDefaultState, hq]

/-- Effective round count `max 1 C.queryRounds` (always `≥ 1` so regularity and concentration
theorems apply uniformly even for zero-query circuits). -/
def effectiveRounds (C : LayeredOracleCircuit) : ℕ := max 1 C.queryRounds

lemma effectiveRounds_eq (C : LayeredOracleCircuit) :
    C.effectiveRounds = max 1 C.queryRounds := by
  unfold effectiveRounds; rfl

/-- Effective parallel slot count `max 1 C.maxParallelSlots` (always `≥ 1`). -/
def effectiveSlots (C : LayeredOracleCircuit) : ℕ := max 1 C.maxParallelSlots

lemma effectiveSlots_eq (C : LayeredOracleCircuit) :
    C.effectiveSlots = max 1 C.maxParallelSlots := by
  unfold effectiveSlots; rfl

/-- Padded round-segment list of length `C.effectiveRounds`: identical to `(splitRounds C.layers).1`
when `C.queryRounds ≥ 1`, and a single dummy no-query round `[([], [])]` otherwise. -/
def paddedSegments (C : LayeredOracleCircuit) : List (List (List GateCode) × List OracleSlot) :=
  let segs := (splitRounds C.layers).1
  if segs.isEmpty then [([], [])] else segs

lemma paddedSegments_eq (C : LayeredOracleCircuit) :
    C.paddedSegments =
      if (splitRounds C.layers).1.isEmpty then [([], [])] else (splitRounds C.layers).1 := by
  unfold paddedSegments; rfl

lemma length_paddedSegments (C : LayeredOracleCircuit) :
    C.paddedSegments.length = C.effectiveRounds := by
  unfold paddedSegments effectiveRounds queryRounds
  have hlen := length_splitRounds_fst C.layers
  cases h : (splitRounds C.layers).1 with
  | nil =>
    rw [h] at hlen
    simp [← hlen]
  | cons p ps =>
    rw [h, List.length_cons] at hlen
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    omega

/-- Exact `ParallelQuantumAlg` corresponding to a well-formed `LayeredOracleCircuit` on `x`. -/
noncomputable def toParallelQuantumAlg (C : LayeredOracleCircuit) (x : List Bool) :
    ParallelQuantumAlg (2 ^ (C.queryWidth + 1) - 1) C.effectiveSlots C.effectiveRounds
      (Fin C.width → Bool) :=
  let segs := C.paddedSegments
  let hlen : segs.length = C.effectiveRounds := C.length_paddedSegments
  let seg (r : Fin C.effectiveRounds) := segs[r.val]'(hlen.symm ▸ r.isLt)
  let initVec : ParallelState (2 ^ (C.queryWidth + 1) - 1) C.effectiveSlots
      (Fin C.width → Bool) :=
    liftDefaultState C.width _ C.effectiveSlots (ket (inputState C.width x))
  let Ustep (r : Fin C.effectiveRounds) :
      ParallelState _ C.effectiveSlots (Fin C.width → Bool) →ₗᵢ[ℂ]
        ParallelState _ C.effectiveSlots (Fin C.width → Bool) :=
    if hr : r.val = 0 then
      (embedSlotsIsometry C.width C.queryWidth C.effectiveSlots (seg r).2).comp
        (liftWorkIsometry C.width _ C.effectiveSlots (runGateLists C.width (seg r).1))
    else
      let prev := seg ⟨r.val - 1, by omega⟩
      (embedSlotsIsometry C.width C.queryWidth C.effectiveSlots (seg r).2).comp
        ((liftWorkIsometry C.width _ C.effectiveSlots (runGateLists C.width (seg r).1)).comp
          (embedSlotsIsometry C.width C.queryWidth C.effectiveSlots prev.2))
  let lastSeg := seg ⟨C.effectiveRounds - 1, by unfold effectiveRounds; omega⟩
  let Upost :
      ParallelState _ C.effectiveSlots (Fin C.width → Bool) →ₗᵢ[ℂ]
        ParallelState _ C.effectiveSlots (Fin C.width → Bool) :=
    (liftWorkIsometry C.width _ C.effectiveSlots
      (runGateLists C.width (splitRounds C.layers).2)).comp
      (embedSlotsIsometry C.width C.queryWidth C.effectiveSlots lastSeg.2)
  let Pacc : ParallelState _ C.effectiveSlots (Fin C.width → Bool) →ₗ[ℂ]
      ParallelState _ C.effectiveSlots (Fin C.width → Bool) :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun p ↦
        if p.1 = defaultQueryTuple _ C.effectiveSlots ∧ p.2 ∈ accepting C.width
        then ψ.ofLp p else 0
      map_add' := fun _ _ ↦ by
        ext p
        by_cases h : p.1 = defaultQueryTuple _ C.effectiveSlots ∧ p.2 ∈ accepting C.width <;>
          simp [h]
      map_smul' := fun _ _ ↦ by
        ext p
        by_cases h : p.1 = defaultQueryTuple _ C.effectiveSlots ∧ p.2 ∈ accepting C.width <;>
          simp [h] }
  { unitary := Ustep
    initState := initVec
    norm_initState := by
      change ‖liftDefaultState C.width _ C.effectiveSlots (ket (inputState C.width x))‖ = 1
      rw [norm_liftDefaultState, norm_ket]
    measOp := Pacc.comp Upost.toLinearMap
    measOp_contractive := fun ψ ↦ by
      have hP : ∀ φ : ParallelState _ C.effectiveSlots (Fin C.width → Bool), ‖Pacc φ‖ ≤ ‖φ‖ := by
        intro φ
        have hsq : ‖Pacc φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_le_sum fun p _ ↦ ?_
          change ‖if p.1 = defaultQueryTuple _ C.effectiveSlots ∧ p.2 ∈ accepting C.width
            then φ.ofLp p else 0‖ ^ 2 ≤ ‖φ.ofLp p‖ ^ 2
          split_ifs
          · exact le_rfl
          · simp
        nlinarith [norm_nonneg (Pacc φ), norm_nonneg φ]
      exact (hP (Upost ψ)).trans_eq (Upost.norm_map ψ) }

/-- Prefix quantum state right before the `r`-th padded round's oracle query. -/
noncomputable def preQueryState (C : LayeredOracleCircuit) (O : Oracle) (x : List Bool)
    (r : ℕ) : Qubits C.width :=
  let segs := C.paddedSegments
  let afterPrev := (segs.take r).foldl
    (fun φ seg ↦ OracleLayer.slotsPhaseIsometry C.width O seg.2 (runGateLists C.width seg.1 φ))
    (ket (inputState C.width x))
  match segs[r]? with
  | none => afterPrev
  | some seg => runGateLists C.width seg.1 afterPrev

lemma preQueryState_eq (C : LayeredOracleCircuit) (O : Oracle) (x : List Bool) (r : ℕ) :
    C.preQueryState O x r =
      let segs := C.paddedSegments
      let afterPrev := (segs.take r).foldl
        (fun φ seg ↦ OracleLayer.slotsPhaseIsometry C.width O seg.2 (runGateLists C.width seg.1 φ))
        (ket (inputState C.width x))
      match segs[r]? with
      | none => afterPrev
      | some seg => runGateLists C.width seg.1 afterPrev := by
  unfold preQueryState; rfl

private lemma paddedSegments_slots_spec {n : ℕ} {C : LayeredOracleCircuit} (hC : C.WellFormed n)
    {seg : List (List GateCode) × List OracleSlot} (hseg : seg ∈ C.paddedSegments) :
    seg.2.length ≤ C.effectiveSlots ∧ ∀ s ∈ seg.2, s.1.length = C.queryWidth + 1 := by
  dsimp only [paddedSegments] at hseg
  split_ifs at hseg with hemp
  · simp only [List.mem_singleton] at hseg
    subst hseg
    exact ⟨Nat.zero_le _, fun _ hs ↦ by simp at hs⟩
  · refine ⟨le_trans (mem_splitRounds_slots_length_le C.layers hseg) (le_max_right 1 _), ?_⟩
    exact (mem_splitRounds_slots_wellFormed hC.2.2 hseg).1

lemma toParallelQuantumAlg_preQueryState {n : ℕ} {C : LayeredOracleCircuit} (hC : C.WellFormed n)
    (O : Oracle) (x : List Bool) (r : Fin C.effectiveRounds) :
    (C.toParallelQuantumAlg x).preQueryState (oracleFinVec C.queryWidth O) r =
      embedSlotsIsometry C.width C.queryWidth C.effectiveSlots
        (C.paddedSegments[r.val]'(C.length_paddedSegments.symm ▸ r.isLt)).2
        (liftDefaultState C.width _ C.effectiveSlots (C.preQueryState O x r.val)) := by
  rcases r with ⟨k, hk⟩
  induction k with
  | zero =>
    rw [ParallelQuantumAlg.preQueryState_eq, ParallelQuantumAlg.stateAfterRounds_zero]
    simp only [toParallelQuantumAlg, ↓reduceDIte]
    change embedSlotsIsometry C.width C.queryWidth C.effectiveSlots
        (C.paddedSegments[0]'(C.length_paddedSegments.symm ▸ hk)).2
        (liftWorkIsometry C.width _ C.effectiveSlots
          (runGateLists C.width (C.paddedSegments[0]'(C.length_paddedSegments.symm ▸ hk)).1)
          (liftDefaultState C.width _ C.effectiveSlots (ket (inputState C.width x)))) = _
    rw [liftWorkIsometry_liftDefault]
    congr 1
    dsimp only [preQueryState]
    have hlt : 0 < C.paddedSegments.length := C.length_paddedSegments.symm ▸ hk
    simp [List.getElem?_eq_getElem hlt]
  | succ m ih =>
    have hm : m < C.effectiveRounds := by omega
    have hstep :
        (C.toParallelQuantumAlg x).preQueryState (oracleFinVec C.queryWidth O) ⟨m + 1, hk⟩ =
        (C.toParallelQuantumAlg x).unitary ⟨m + 1, hk⟩
          (parallelPhaseOracle (oracleFinVec C.queryWidth O)
            ((C.toParallelQuantumAlg x).preQueryState (oracleFinVec C.queryWidth O) ⟨m, hm⟩)) := by
      rw [ParallelQuantumAlg.preQueryState_eq, ParallelQuantumAlg.stateAfterRounds_succ,
        ParallelQuantumAlg.preQueryState_eq]
    rw [hstep, ih hm]
    simp only [toParallelQuantumAlg, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    have hmem_m : C.paddedSegments[m]'(C.length_paddedSegments.symm ▸ hm) ∈ C.paddedSegments :=
      List.getElem_mem _
    obtain ⟨hlen_m, hslot_m⟩ := paddedSegments_slots_spec hC hmem_m
    change embedSlotsIsometry C.width C.queryWidth C.effectiveSlots
        (C.paddedSegments[m + 1]'(C.length_paddedSegments.symm ▸ hk)).2
        (liftWorkIsometry C.width _ C.effectiveSlots
          (runGateLists C.width (C.paddedSegments[m + 1]'(C.length_paddedSegments.symm ▸ hk)).1)
          (embedSlotsIsometry C.width C.queryWidth C.effectiveSlots
            (C.paddedSegments[m]'(C.length_paddedSegments.symm ▸ hm)).2
            (parallelPhaseOracle (oracleFinVec C.queryWidth O)
              (embedSlotsIsometry C.width C.queryWidth C.effectiveSlots
                (C.paddedSegments[m]'(C.length_paddedSegments.symm ▸ hm)).2
                (liftDefaultState C.width _ C.effectiveSlots (C.preQueryState O x m)))))) = _
    rw [embed_oracle_embed_liftDefault O _ hlen_m hslot_m, liftWorkIsometry_liftDefault]
    congr 1
    dsimp only [preQueryState]
    have hlt_m : m < C.paddedSegments.length := C.length_paddedSegments.symm ▸ hm
    have hlt_s : m + 1 < C.paddedSegments.length := C.length_paddedSegments.symm ▸ hk
    rw [List.getElem?_eq_getElem hlt_m, List.getElem?_eq_getElem hlt_s,
      List.take_succ_eq_append_getElem hlt_m, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **Exact acceptance-probability agreement** between `LayeredOracleCircuit` and its
`ParallelQuantumAlg` view. -/
theorem toParallelQuantumAlg_acceptProb {n : ℕ} {C : LayeredOracleCircuit} (hC : C.WellFormed n)
    (O : Oracle) (x : List Bool) :
    (C.toParallelQuantumAlg x).acceptProb (oracleFinVec C.queryWidth O) = C.acceptProb O x := by
  have hd : 1 ≤ C.effectiveRounds := le_max_left 1 _
  set last : Fin C.effectiveRounds := ⟨C.effectiveRounds - 1, by omega⟩
  have hfin : (C.toParallelQuantumAlg x).finalState (oracleFinVec C.queryWidth O) =
      parallelPhaseOracle (oracleFinVec C.queryWidth O)
        ((C.toParallelQuantumAlg x).preQueryState (oracleFinVec C.queryWidth O) last) := by
    rw [ParallelQuantumAlg.finalState_eq, ParallelQuantumAlg.preQueryState_eq]
    have h1 : (C.toParallelQuantumAlg x).stateAfterRounds (oracleFinVec C.queryWidth O)
        C.effectiveRounds le_rfl =
        (C.toParallelQuantumAlg x).stateAfterRounds (oracleFinVec C.queryWidth O)
          ((C.effectiveRounds - 1) + 1) (by omega) := by
      congr 1; omega
    rw [h1, ParallelQuantumAlg.stateAfterRounds_succ]
  have hmem_last : C.paddedSegments[last.val]'(C.length_paddedSegments.symm ▸ last.isLt) ∈
      C.paddedSegments := List.getElem_mem _
  obtain ⟨hlen_last, hslot_last⟩ := paddedSegments_slots_spec hC hmem_last
  have hpost :
      (liftWorkIsometry C.width _ C.effectiveSlots (runGateLists C.width (splitRounds C.layers).2))
        (embedSlotsIsometry C.width C.queryWidth C.effectiveSlots
          (C.paddedSegments[last.val]'(C.length_paddedSegments.symm ▸ last.isLt)).2
          ((C.toParallelQuantumAlg x).finalState (oracleFinVec C.queryWidth O))) =
      liftDefaultState C.width _ C.effectiveSlots (C.run O x) := by
    rw [hfin, toParallelQuantumAlg_preQueryState hC O x last,
      embed_oracle_embed_liftDefault O _ hlen_last hslot_last, liftWorkIsometry_liftDefault]
    congr 1
    dsimp only [preQueryState]
    have hlt_last : last.val < C.paddedSegments.length := C.length_paddedSegments.symm ▸ last.isLt
    rw [List.getElem?_eq_getElem hlt_last]
    have htake :
        C.paddedSegments.take last.val ++ [C.paddedSegments[last.val]] = C.paddedSegments := by
      have := List.take_succ_eq_append_getElem hlt_last
      have hlast_eq : last.val + 1 = C.paddedSegments.length := by
        rw [C.length_paddedSegments]; dsimp only [last]; omega
      rw [← this, hlast_eq, List.take_length]
    have hfold :
        OracleLayer.slotsPhaseIsometry C.width O C.paddedSegments[last.val].2
          (runGateLists C.width C.paddedSegments[last.val].1
            ((C.paddedSegments.take last.val).foldl
              (fun φ seg ↦ OracleLayer.slotsPhaseIsometry C.width O seg.2
                (runGateLists C.width seg.1 φ))
              (ket (inputState C.width x)))) =
        C.paddedSegments.foldl
          (fun φ seg ↦ OracleLayer.slotsPhaseIsometry C.width O seg.2
            (runGateLists C.width seg.1 φ))
          (ket (inputState C.width x)) := by
      conv_rhs => rw [← htake]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hfold]
    unfold run
    rw [runLayers_eq_splitRounds]
    congr 1
    dsimp only [paddedSegments]
    split_ifs with hemp
    · have hnil : (splitRounds C.layers).1 = [] := List.isEmpty_iff.mp hemp
      rw [hnil]
      simp only [List.foldl_cons, List.foldl_nil]
      have hnil_g : runGateLists C.width [] (ket (inputState C.width x)) =
          ket (inputState C.width x) := by
        change (Circuit.eval (Circuit.ofCodes C.width ([] : List (List GateCode)).flatten)) _ = _
        simp [Circuit.eval_nil]
      rw [hnil_g]
      ext z
      change (OracleLayer.slotsPhase O z []) * _ = _
      simp [OracleLayer.slotsPhase]
    · rfl
  rw [ParallelQuantumAlg.acceptProb_eq]
  unfold acceptProb measureProb
  have hmeas : (C.toParallelQuantumAlg x).measOp
      ((C.toParallelQuantumAlg x).finalState (oracleFinVec C.queryWidth O)) =
      WithLp.toLp 2 fun p : QueryTuple (2 ^ (C.queryWidth + 1) - 1) C.effectiveSlots ×
          (Fin C.width → Bool) ↦
        if p.1 = defaultQueryTuple _ C.effectiveSlots ∧ p.2 ∈ accepting C.width
        then (C.run O x).ofLp p.2 else 0 := by
    change WithLp.toLp 2 (fun p ↦
      if p.1 = defaultQueryTuple _ C.effectiveSlots ∧ p.2 ∈ accepting C.width
      then ((liftWorkIsometry C.width _ C.effectiveSlots
          (runGateLists C.width (splitRounds C.layers).2))
        (embedSlotsIsometry C.width C.queryWidth C.effectiveSlots
          (C.paddedSegments[last.val]'(C.length_paddedSegments.symm ▸ last.isLt)).2
          ((C.toParallelQuantumAlg x).finalState (oracleFinVec C.queryWidth O)))).ofLp p
      else 0) = _
    rw [hpost]
    ext ⟨q, z⟩
    by_cases hq : q = defaultQueryTuple _ C.effectiveSlots <;>
      by_cases hz : z ∈ accepting C.width <;> simp [liftDefaultState, hq, hz]
  rw [hmeas, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (defaultQueryTuple _ C.effectiveSlots)]
  · have hfilt : Finset.univ.filter (fun z : Fin C.width → Bool ↦ z ∈ accepting C.width) =
        accepting C.width := by
      ext z; simp
    calc ∑ z : Fin C.width → Bool,
            ‖(WithLp.toLp 2 fun p : QueryTuple (2 ^ (C.queryWidth + 1) - 1) C.effectiveSlots ×
                (Fin C.width → Bool) ↦
              if p.1 = defaultQueryTuple _ C.effectiveSlots ∧ p.2 ∈ accepting C.width
              then (C.run O x).ofLp p.2 else 0).ofLp
              (defaultQueryTuple _ C.effectiveSlots, z)‖ ^ 2
        = ∑ z : Fin C.width → Bool,
            if z ∈ accepting C.width then ‖(C.run O x).ofLp z‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          change ‖if defaultQueryTuple _ C.effectiveSlots = defaultQueryTuple _ C.effectiveSlots ∧
            z ∈ accepting C.width then (C.run O x).ofLp z else 0‖ ^ 2 = _
          by_cases hz : z ∈ accepting C.width <;> simp [hz]
      _ = ∑ z ∈ accepting C.width, ‖(C.run O x).ofLp z‖ ^ 2 := by
          rw [← Finset.sum_filter, hfilt]
  · intro q _ hq
    exact Finset.sum_eq_zero fun z _ ↦ by simp [hq]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Acceptance probability of a well-formed `LayeredOracleCircuit` is a multilinear polynomial of
degree at most `2 * (C.effectiveRounds * C.effectiveSlots)` in `oracleFinVec C.queryWidth O`. -/
theorem acceptProb_mem_lowDegree {n : ℕ} {C : LayeredOracleCircuit} (_hC : C.WellFormed n)
    (x : List Bool) :
    (fun y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool ↦
      (C.toParallelQuantumAlg x).acceptProb y) ∈
      lowDegree ℝ (Fin (2 ^ (C.queryWidth + 1) - 1))
        (2 * (C.effectiveRounds * C.effectiveSlots)) :=
  ParallelQuantumAlg.acceptProb_mem_lowDegree (C.toParallelQuantumAlg x)

lemma depth_ofLayeredCircuit (C : LayeredCircuit) :
    (ofLayeredCircuit C).depth = C.depth := by
  simp [depth, ofLayeredCircuit, LayeredCircuit.depth]

lemma wellFormed_ofGateCodes {n W : ℕ} {gs : List GateCode} (hn : n ≤ W) (hW : 0 < W)
    (hgs : ∀ g ∈ gs, g.WellFormed W) :
    (ofGateCodes W gs).WellFormed n := by
  refine ⟨hn, hW, ?_⟩
  intro L' hL'
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hL'
  refine ⟨fun g' hg' ↦ ?_, ?_⟩
  · rw [List.mem_singleton.mp hg']; exact hgs g hg
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, gateCodeWires]
    have hwf := hgs g hg
    rcases g with ⟨b, t, cs⟩
    cases b
    · exact hwf.2.1
    · rw [hwf.2]; simp

lemma wellFormed_ofLayeredCircuit {n : ℕ} {C : LayeredCircuit} (hC : C.WellFormed n) :
    (ofLayeredCircuit C).WellFormed n := by
  refine ⟨hC.1, hC.2.1, ?_⟩
  intro L' hL'
  obtain ⟨layer, hlayer, rfl⟩ := List.mem_map.mp hL'
  exact hC.2.2 layer hlayer

@[fun_prop]
theorem computableInPolyTime_oracleLayer_gates {α : Type} {enc : α ↪ List Bool}
    {gs : α → List GateCode}
    (hgs : ComputableInPolyTime gs enc (encList encGateCode)) :
    ComputableInPolyTime (fun a ↦ OracleLayer.gates (gs a)) enc encOracleLayer :=
  ((ComputableInPolyTime.sumInl (encList encGateCode) (encList encOracleSlot)).comp hgs).of_enc_eq
    fun _ ↦ rfl

@[fun_prop]
theorem computableInPolyTime_oracleLayer_query {α : Type} {enc : α ↪ List Bool}
    {slots : α → List OracleSlot}
    (hslots : ComputableInPolyTime slots enc (encList encOracleSlot)) :
    ComputableInPolyTime (fun a ↦ OracleLayer.query (slots a)) enc encOracleLayer :=
  ((ComputableInPolyTime.sumInr (encList encGateCode) (encList encOracleSlot)).comp
    hslots).of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem computableInPolyTime_ofGateCodes {α : Type} {enc : α ↪ List Bool}
    {width : α → ℕ} {gs : α → List GateCode}
    (hw : ComputableInPolyTime width enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encGateCode)) :
    ComputableInPolyTime (fun a ↦ ofGateCodes (width a) (gs a)) enc encLayeredOracleCircuit := by
  open scoped LayeredOracleCircuit in
  have hlayer : ComputableInPolyTime (fun g : GateCode ↦ OracleLayer.gates [g])
      encGateCode encOracleLayer := by
    have hsing : ComputableInPolyTime (fun g : GateCode ↦ [g]) encGateCode (encList encGateCode) :=
      by fun_prop
    exact computableInPolyTime_oracleLayer_gates hsing
  have hmap : ComputableInPolyTime
      (fun a ↦ (gs a).map fun g ↦ OracleLayer.gates [g]) enc (encList encOracleLayer) :=
    (ComputableInPolyTime.map hlayer).comp hgs
  exact (hw.prod ((ComputableInPolyTime.const 0).prod hmap)).of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem computableInPolyTime_ofLayeredCircuit {α : Type} {enc : α ↪ List Bool}
    {C : α → LayeredCircuit}
    (hC : ComputableInPolyTime C enc encLayeredCircuit) :
    ComputableInPolyTime (fun a ↦ ofLayeredCircuit (C a)) enc encLayeredOracleCircuit := by
  open scoped LayeredCircuit LayeredOracleCircuit in
  have hw : ComputableInPolyTime (fun a ↦ (C a).width) enc encUnary := by fun_prop
  have hls : ComputableInPolyTime (fun a ↦ (C a).layers) enc (encList (encList encGateCode)) := by
    fun_prop
  have hgate : ComputableInPolyTime OracleLayer.gates (encList encGateCode) encOracleLayer :=
    computableInPolyTime_oracleLayer_gates ComputableInPolyTime.id'
  have hmap : ComputableInPolyTime (fun a ↦ (C a).layers.map OracleLayer.gates) enc
      (encList encOracleLayer) := (ComputableInPolyTime.map hgate).comp hls
  exact (hw.prod ((ComputableInPolyTime.const 0).prod hmap)).of_enc_eq fun _ ↦ rfl

end LayeredOracleCircuit

end Papers.arxiv_2608_19158
