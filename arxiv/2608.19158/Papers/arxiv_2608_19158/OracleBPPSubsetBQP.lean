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

public import Papers.arxiv_2608_19158.ComplexityClasses

import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Circuit.Quantum.Reversible.Circuit
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Foundations.Quantum.Measurement
import Mathlib.Data.List.GetD
import Papers.arxiv_2608_19158.OraclePTMReplay

/-!
# Relativized Containment `PromiseBPP^O ⊆ PromiseBQP^O`

This module proves that every relativized bounded-error probabilistic polynomial-time promise
problem is solvable by a polynomial-time uniform family of layered quantum oracle circuits with
exact acceptance-probability preservation (`PromiseBPPOracle_subset_PromiseBQPOracle`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Construction

Given a canonical clocked oracle PTM `code : OraclePTMCode` with polynomial clock
`T n = code.c * (n + 1) ^ code.d`, we compile the polynomial-time step-query extractor
`ptmStepQueryFn` and final acceptance predicate `ptmFinalAcceptFn` (from `OraclePTMReplay.lean`)
into uniform De Morgan Boolean circuits via
`Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily`. On an input `x` of length `n`, the
layered quantum oracle circuit:
1. Prepares all `T n` fair coins in uniform superposition via `Cslib.Quantum.hadamardCodes`.
2. For each step `t < T n`, runs the wire-remapped reversible compilation of `stepCirc (n, t)` on
   fresh ancillas, copies its `T n + 1` output bits onto fresh query wires `qs n t`, and applies
   the three-layer phase-to-bit oracle gadget `[H a_t; query [(qs n t, a_t)]; H a_t]` to write
   `O(w_t)` coherently onto answer qubit `a_t`.
3. Runs the wire-remapped reversible compilation of `finalCirc n`, copies the acceptance bit onto
   a fresh wire, and swaps it into qubit `0`.

## Main results

* `Papers.arxiv_2608_19158.exists_uniformOracleCircuitFamily_of_oraclePTMCode`: exact quantum
  oracle circuit simulation of any `OraclePTMCode`.
* `Papers.arxiv_2608_19158.PromiseBPPOracle_subset_PromiseBQPOracle`:
  `PromiseBPPOracle O ⊆ PromiseBQPOracle O` for every oracle `O`.
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.Quantum Cslib.Quantum.GateCode Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.BitString Turing Turing.MultiTapeTM Turing.MultiTapeMachine

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Wire Remapping, Singleton Gate Layers, and Phase-to-Bit Oracle Gadget -/

section QuantumGadgets

/-- Keep input wires `< m` in place and relocate ancilla wires `≥ m` to `[off, ∞)`. -/
private def shiftAbove (m off w : ℕ) : ℕ :=
  if w < m then w else w - m + off

/-- Apply `shiftAbove m off` to every wire of a `GateCode`. -/
private def remapGate (m off : ℕ) (g : GateCode) : GateCode :=
  (g.1, shiftAbove m off g.2.1, g.2.2.map (shiftAbove m off))

private lemma shiftAbove_injective {m off : ℕ} (h : m ≤ off) :
    Function.Injective (shiftAbove m off) := by
  intro a b hab
  unfold shiftAbove at hab
  split_ifs at hab <;> omega

private lemma shiftAbove_lt {m off G W w : ℕ} (hmo : m ≤ off) (hW : off + G ≤ W)
    (hw : w < m + G) : shiftAbove m off w < W := by
  unfold shiftAbove
  split_ifs <;> omega

private lemma wellFormed_remapGate {m off G W : ℕ} {g : GateCode}
    (hmo : m ≤ off) (hW : off + G ≤ W) (hg : g.WellFormed (m + G)) :
    (remapGate m off g).WellFormed W := by
  rcases g with ⟨b, t, cs⟩
  cases b with
  | true =>
    rcases hg with ⟨ht, rfl⟩
    exact ⟨shiftAbove_lt hmo hW ht, rfl⟩
  | false =>
    rcases hg with ⟨hlen, hnd, hlt⟩
    refine ⟨by simpa [remapGate] using hlen, ?_, ?_⟩
    · have hnd' : ((t :: cs).map (shiftAbove m off)).Nodup :=
        hnd.map (shiftAbove_injective hmo)
      simpa [remapGate] using hnd'
    · intro i hi
      simp only [List.mem_cons, List.mem_map] at hi
      rcases hi with rfl | ⟨w, hw, rfl⟩
      · exact shiftAbove_lt hmo hW (hlt t (List.mem_cons_self ..))
      · exact shiftAbove_lt hmo hW (hlt w (List.mem_cons_of_mem _ hw))

private lemma isClassical_map_remapGate {m off G W : ℕ} {gs : List GateCode}
    (hmo : m ≤ off) (hW : off + G ≤ W) (hgs : IsClassical (m + G) gs) :
    IsClassical W (gs.map (remapGate m off)) := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  obtain ⟨h1, h2⟩ := hgs g₀ hg₀
  exact ⟨h1, wellFormed_remapGate hmo hW h2⟩

private lemma list_all_map_congr {α : Type*} (l : List α) (f g : α → Bool)
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons, h a (List.mem_cons_self ..),
      ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

private lemma readBit_classicalRun_map_remapGate {m off G W : ℕ} {gs : List GateCode}
    (hmo : m ≤ off) (hW : off + G ≤ W) (hgs : IsClassical (m + G) gs)
    (Y : Fin W → Bool) (Y₀ : Fin (m + G) → Bool)
    (hagree : ∀ w < m + G, readBit Y (shiftAbove m off w) = readBit Y₀ w) :
    (∀ w < m + G,
      readBit (classicalRun (gs.map (remapGate m off)) Y) (shiftAbove m off w) =
        readBit (classicalRun gs Y₀) w) ∧
    (∀ q, (∀ w < m + G, shiftAbove m off w ≠ q) →
      readBit (classicalRun (gs.map (remapGate m off)) Y) q = readBit Y q) := by
  induction gs generalizing Y Y₀ with
  | nil =>
    exact ⟨fun w hw ↦ hagree w hw, fun _ _ ↦ rfl⟩
  | cons g gs ih =>
    obtain ⟨⟨h1, h2⟩, hgs'⟩ := IsClassical.cons.mp hgs
    have ht : target g < m + G := by
      rcases g with ⟨b, t, cs⟩; subst h1
      exact h2.2.2 t (List.mem_cons_self ..)
    have hcs_lt : ∀ c ∈ controls g, c < m + G := by
      rcases g with ⟨b, t, cs⟩; subst h1
      intro c hc; exact h2.2.2 c (List.mem_cons_of_mem _ hc)
    have hall : (controls (remapGate m off g)).all (readBit Y) =
        (controls g).all (readBit Y₀) := by
      simp only [remapGate, controls_mk, List.all_map]
      exact list_all_map_congr (controls g) _ _ fun c hc ↦ hagree c (hcs_lt c hc)
    have hstep_agree : ∀ w < m + G,
        readBit (classicalStep (remapGate m off g) Y) (shiftAbove m off w) =
          readBit (classicalStep g Y₀) w := by
      intro w hw
      rw [readBit_classicalStep, readBit_classicalStep, hagree w hw, hall]
      have hts : target (remapGate m off g) = shiftAbove m off (target g) := rfl
      have hts_lt : shiftAbove m off (target g) < W := shiftAbove_lt hmo hW ht
      rw [hts]
      have heq : (shiftAbove m off w = shiftAbove m off (target g)) ↔ w = target g :=
        (shiftAbove_injective hmo).eq_iff
      simp [heq, hts_lt, ht]
    have hstep_off : ∀ q, (∀ w < m + G, shiftAbove m off w ≠ q) →
        readBit (classicalStep (remapGate m off g) Y) q = readBit Y q := by
      intro q hq
      rw [readBit_classicalStep]
      have hne : q ≠ target (remapGate m off g) := Ne.symm (hq (target g) ht)
      simp [hne]
    have ⟨ih1, ih2⟩ := ih hgs' (classicalStep (remapGate m off g) Y) (classicalStep g Y₀)
      hstep_agree
    refine ⟨ih1, fun q hq ↦ ?_⟩
    rw [List.map_cons, classicalRun_cons, ih2 q hq, hstep_off q hq]

private lemma target_ge_of_mem_reversible_codes {m z : ℕ} {gates : List (Op × List ℕ)}
    {g : GateCode} (hg : g ∈ Reversible.codes m z gates) : m ≤ target g := by
  unfold Reversible.codes at hg
  obtain ⟨⟨⟨op, args⟩, idx⟩, _, hmem⟩ := List.mem_flatMap.mp hg
  cases op <;> simp only [Reversible.gateCodes] at hmem <;> (try split_ifs at hmem) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  · rcases hmem with rfl; simp
  · rcases hmem with rfl | rfl <;> simp
  · rcases hmem with rfl; simp
  · rcases hmem with rfl; simp
  · rcases hmem with rfl; simp
  · rcases hmem with rfl | rfl | rfl <;> simp

private lemma target_mem_block_of_mem_remap_codes {m off : ℕ} {gates : List (Op × List ℕ)}
    {g : GateCode}
    (hg : g ∈ (Reversible.codes m (m + gates.length) gates).map (remapGate m off)) :
    off ≤ target g ∧ target g < off + gates.length := by
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  have hge := target_ge_of_mem_reversible_codes hg₀
  have hlt : target g₀ < m + gates.length := by
    unfold Reversible.codes at hg₀
    obtain ⟨⟨⟨op, args⟩, idx⟩, hidx, hmem⟩ := List.mem_flatMap.mp hg₀
    have hidx_lt : idx < gates.length := by have := (List.mem_zipIdx hidx).2.1; omega
    cases op <;> simp only [Reversible.gateCodes] at hmem <;> (try split_ifs at hmem) <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    · rcases hmem with rfl; simp [hidx_lt]
    · rcases hmem with rfl | rfl <;> simp [hidx_lt]
    · rcases hmem with rfl; simp [hidx_lt]
    · rcases hmem with rfl; simp [hidx_lt]
    · rcases hmem with rfl; simp [hidx_lt]
    · rcases hmem with rfl | rfl | rfl <;> simp [hidx_lt]
  change off ≤ shiftAbove m off (target g₀) ∧ shiftAbove m off (target g₀) < off + gates.length
  unfold shiftAbove
  rw [ite_eq_right (by omega)]
  omega

/-- Running a shifted reversible Boolean circuit on `[0, m)` with zeroed ancillas
`[off, off + G + 1)` preserves every qubit outside `[off, off + G)` and writes every wire `w`
of `evalCode` onto `shiftAbove m off w`. -/
private lemma readBit_classicalRun_remap_codes {m off W : ℕ}
    {gates : List (Op × List ℕ)} (hmo : m ≤ off) (hW : off + gates.length + 1 ≤ W)
    {Y : Fin W → Bool} (hzero : ∀ j < gates.length + 1, readBit Y (off + j) = false) :
    let gs := (Reversible.codes m (m + gates.length) gates).map (remapGate m off)
    (∀ q, (q < off ∨ off + gates.length ≤ q) → readBit (classicalRun gs Y) q = readBit Y q) ∧
    (∀ w < m + gates.length + 1,
      readBit (classicalRun gs Y) (shiftAbove m off w) =
        (evalCode interpretation false (List.ofFn fun i : Fin m ↦ readBit Y i.val) gates).getD w
          false) := by
  let G := gates.length
  let gs := (Reversible.codes m (m + G) gates).map (remapGate m off)
  have hcls : IsClassical (m + (G + 1)) (Reversible.codes m (m + G) gates) :=
    Reversible.isClassical_codes le_rfl (by omega)
  let xs : List Bool := List.ofFn fun i : Fin m ↦ readBit Y i.val
  let Y₀ : Fin (m + (G + 1)) → Bool := fun i ↦ if i.val < m then readBit Y i.val else false
  have hY₀_eq : ∀ p, readBit Y₀ p = xs.getD p false := by
    intro p
    by_cases hp : p < m
    · rw [readBit_of_lt Y₀ (by omega)]
      simp [Y₀, hp, xs, List.getD_eq_getElem?_getD]
    · by_cases hp' : p < m + (G + 1)
      · rw [readBit_of_lt Y₀ hp']
        simp [Y₀, hp, xs, List.getD_eq_getElem?_getD]
      · rw [readBit_of_le Y₀ (by omega)]
        simp [xs, List.getD_eq_getElem?_getD, show m ≤ p by omega]
  have hagree : ∀ w < m + (G + 1), readBit Y (shiftAbove m off w) = readBit Y₀ w := by
    intro w hw
    unfold shiftAbove
    by_cases hwm : w < m
    · rw [ite_eq_left hwm, readBit_of_lt Y₀ hw]; simp [Y₀, hwm]
    · rw [ite_eq_right hwm, readBit_of_lt Y₀ hw]; simp only [Y₀, hwm, ↓reduceIte]
      rw [show w - m + off = off + (w - m) by omega]
      exact hzero (w - m) (by omega)
  have hmap := readBit_classicalRun_map_remapGate (G := G + 1) hmo (by omega) hcls Y Y₀ hagree
  refine ⟨fun q hq ↦ ?_, fun w hw ↦ ?_⟩
  · refine readBit_classicalRun_of_forall_ne (fun g hg ↦ ?_) Y
    have hblk := target_mem_block_of_mem_remap_codes hg
    omega
  · rw [hmap.1 w (by omega)]
    exact Reversible.readBit_classicalRun_codes (W := m + (G + 1)) le_rfl (by omega)
      (by simp [xs]) hY₀_eq w

private lemma wellFormedGateLayer_singleton {W : ℕ} {g : GateCode} (hg : g.WellFormed W) :
    WellFormedGateLayer W [g] := by
  rw [wellFormedGateLayer_iff]
  refine ⟨fun g' hg' ↦ by simp only [List.mem_singleton] at hg'; subst hg'; exact hg, ?_⟩
  rcases g with ⟨b, t, cs⟩
  cases b with
  | true =>
    rcases hg with ⟨_, rfl⟩
    simp [gateCodeWires_eq]
  | false =>
    simpa [gateCodeWires_eq] using hg.2.1

private lemma runLayers_map_singleton_gates (W : ℕ) (O : Oracle) (gs : List GateCode)
    (ψ : Qubits W) :
    LayeredOracleCircuit.runLayers W O (gs.map fun g ↦ OracleLayer.gates [g]) ψ =
      Quantum.Circuit.eval (Quantum.Circuit.ofCodes W gs) ψ := by
  induction gs generalizing ψ with
  | nil =>
    rw [List.map_nil, LayeredOracleCircuit.runLayers_nil, Quantum.Circuit.ofCodes_nil,
      Quantum.Circuit.eval_nil]
  | cons g gs ih =>
    rw [List.map_cons, LayeredOracleCircuit.runLayers_cons, OracleLayer.eval_gates, ih,
      show g :: gs = [g] ++ gs from rfl, Quantum.Circuit.ofCodes_append,
      Quantum.Circuit.eval_append]

/-- Linear isometry corresponding to executing a list of oracle layers. -/
private noncomputable def runLayersIsometry (W : ℕ) (O : Oracle) :
    List OracleLayer → (Qubits W →ₗᵢ[ℂ] Qubits W)
  | [] => LinearIsometry.id
  | L :: ls => (runLayersIsometry W O ls).comp (L.eval W O)

private lemma runLayersIsometry_apply (W : ℕ) (O : Oracle) (ls : List OracleLayer) (ψ : Qubits W) :
    runLayersIsometry W O ls ψ = LayeredOracleCircuit.runLayers W O ls ψ := by
  induction ls generalizing ψ with
  | nil =>
    rw [runLayersIsometry, LinearIsometry.id_apply, LayeredOracleCircuit.runLayers_nil]
  | cons L ls ih =>
    change runLayersIsometry W O ls (L.eval W O ψ) = _
    rw [ih, LayeredOracleCircuit.runLayers_cons]

/-- Trailing `false` bits do not change `lsbValue`. -/
private lemma lsbValue_append_replicate_false (w : List Bool) (k : ℕ) :
    lsbValue (w ++ List.replicate k false) = lsbValue w := by
  induction w with
  | nil =>
    simp only [List.nil_append, lsbValue]
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, lsbValue, ih]
  | cons b ws ih =>
    simp [List.cons_append, lsbValue, ih]

/-- Three-layer phase-to-bit oracle gadget: `[H a, query [(qs, a)], H a]` maps `|Y⟩` (with
`readBit Y a = false` and `a ∉ qs`) deterministically to `|Y[a ↦ O(w)]⟩` when `qs` holds
`encodeQueryNat w`, or leaves `a = false` when `qs` holds `0`. -/
private lemma runLayers_phaseToBit {W : ℕ} (O : Oracle) (qs : List ℕ) {a : ℕ}
    (ha : a < W) (hanot : a ∉ qs) (Y : Fin W → Bool) (hYa : Y ⟨a, ha⟩ = false) :
    let u := lsbValue (qs.map (readBit Y))
    let b_ans : Bool := match decodeQueryNat u with | none => false | some w => O w
    LayeredOracleCircuit.runLayers W O
      [OracleLayer.gates [(true, a, [])], OracleLayer.query [(qs, a)],
        OracleLayer.gates [(true, a, [])]] (ket Y) =
      ket (Function.update Y ⟨a, ha⟩ b_ans) := by
  intro u b_ans
  obtain ⟨gH, hgH⟩ : ∃ gH, toPlacedGate? W (true, a, []) = some gH :=
    Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr ⟨ha, rfl⟩)
  have hofH : Quantum.Circuit.ofCodes W [(true, a, [])] = [gH] := by
    simp [Quantum.Circuit.ofCodes, hgH]
  set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hs2 : s * s = (2 : ℂ)⁻¹ := by
    have hreal : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    calc s * s = (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
          simp [s, Complex.ofReal_mul]
      _ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := congrArg Complex.ofReal hreal
      _ = (2 : ℂ)⁻¹ := by simp
  have hY0 : Function.update Y ⟨a, ha⟩ false = Y := by
    funext i; by_cases hi : i = ⟨a, ha⟩
    · subst hi; simp [hYa]
    · simp [hi]
  have hH_ket (c : Bool) :
      Quantum.Circuit.eval (Quantum.Circuit.ofCodes W [(true, a, [])])
          (ket (Function.update Y ⟨a, ha⟩ c)) =
        s • ket (Function.update Y ⟨a, ha⟩ false) +
          ((if c then (-1 : ℂ) else 1) * s) • ket (Function.update Y ⟨a, ha⟩ true) := by
    rw [hofH, Quantum.Circuit.eval_cons, Quantum.Circuit.eval_nil,
      eval_toPlacedGate_hadamard_ket hgH ha, Fintype.sum_bool]
    simp only [Function.update_self, Function.update_idem, Bool.and_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, one_mul, add_comm]
    rfl
  have hphase (c : Bool) :
      OracleLayer.slotsPhaseIsometry W O [(qs, a)] (ket (Function.update Y ⟨a, ha⟩ c)) =
        (if c && b_ans then (-1 : ℂ) else 1) • ket (Function.update Y ⟨a, ha⟩ c) := by
    ext z
    rw [OracleLayer.slotsPhaseIsometry_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    by_cases hz : z = Function.update Y ⟨a, ha⟩ c
    · subst hz
      simp only [↓reduceIte, mul_one]
      rw [OracleLayer.slotsPhase_eq, List.map_singleton, List.prod_singleton,
        OracleLayer.slotPhase_eq]
      have hqs : qs.map (readBit (Function.update Y ⟨a, ha⟩ c)) = qs.map (readBit Y) := by
        refine List.map_congr_left fun q hq ↦ ?_
        have hne : q ≠ a := fun h ↦ hanot (h ▸ hq)
        by_cases hqW : q < W
        · rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW,
            Function.update_of_ne (fun h ↦ hne (congrArg Fin.val h))]
        · rw [readBit_of_le _ (not_lt.mp hqW), readBit_of_le _ (not_lt.mp hqW)]
      rw [hqs, readBit_of_lt _ ha, Function.update_self]
      cases hd : decodeQueryNat (lsbValue (qs.map (readBit Y))) with
      | none => simp [b_ans, u, hd]
      | some w => simp [b_ans, u, hd]
    · simp [hz]
  simp only [LayeredOracleCircuit.runLayers_cons, LayeredOracleCircuit.runLayers_nil,
    OracleLayer.eval_gates, OracleLayer.eval_query]
  rw [← hY0, hH_ket false]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, map_add, map_smul, hphase,
    Bool.false_and, Bool.true_and, one_smul, hH_ket false, hH_ket true, Function.update_idem]
  have hs2' : s ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, hs2]
  cases hb : b_ans <;> simp only [Bool.false_eq_true, ↓reduceIte, one_smul, one_mul, smul_add,
    smul_smul, neg_mul, neg_smul]
  · ext z
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul]
    ring_nf
    rw [hs2']
    ring
  · ext z
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul]
    ring_nf
    rw [hs2']
    ring

private lemma computableInPolyTime_shiftAbove {γ : Type} {enc : γ ↪ List Bool}
    {m off w : γ → ℕ}
    (hm : ComputableInPolyTime m enc encUnary)
    (hoff : ComputableInPolyTime off enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun c ↦ shiftAbove (m c) (off c) (w c)) enc encUnary := by
  have hcmp : ComputableInPolyTime (fun c ↦ decide (w c < m c)) enc encBool := by fun_prop
  have hsub : ComputableInPolyTime (fun c ↦ w c - m c + off c) enc encUnary := by
    have hs := ComputableInPolyTime.unary_sub' hw hm
    fun_prop
  exact (ComputableInPolyTime.ite hcmp hw hsub).of_enc_eq fun c ↦ by
    unfold shiftAbove; simp

private lemma computableInPolyTime_remapGate {γ : Type} {enc : γ ↪ List Bool}
    {m off : γ → ℕ} {g : γ → GateCode}
    (hm : ComputableInPolyTime m enc encUnary)
    (hoff : ComputableInPolyTime off enc encUnary)
    (hg : ComputableInPolyTime g enc encGateCode) :
    ComputableInPolyTime (fun c ↦ remapGate (m c) (off c) (g c)) enc encGateCode := by
  have hshift : ComputableInPolyTime
      (fun p : γ × ℕ ↦ shiftAbove (m p.1) (off p.1) p.2) (encPair enc encUnary) encUnary :=
    computableInPolyTime_shiftAbove (hm.comp (ComputableInPolyTime.fst enc encUnary))
      (hoff.comp (ComputableInPolyTime.fst enc encUnary)) (ComputableInPolyTime.snd enc encUnary)
  have hb : ComputableInPolyTime (fun c ↦ (g c).1) enc encBool := by fun_prop
  have ht : ComputableInPolyTime (fun c ↦ shiftAbove (m c) (off c) (g c).2.1) enc encUnary :=
    computableInPolyTime_shiftAbove hm hoff (by fun_prop)
  have hcs : ComputableInPolyTime
      (fun c ↦ (g c).2.2.map (shiftAbove (m c) (off c))) enc (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (by fun_prop) hshift
  exact hb.prod (ht.prod hcs)

end QuantumGadgets

/-! ### Part 2: Modular Layout and Uniform Quantum Oracle Circuit Assembly -/

section SimLayout

/-- Compiled step/final Boolean circuits and polynomial step-size bound for an `OraclePTMCode`. -/
private structure SimData (M : OraclePTMCode) where
  stepCirc : (p : ℕ × ℕ) → Circuits.Circuit signature (ptmSimBaseWidth M p.1)
    (ptmSimClock M p.1 + 1)
  hstepCirc_pt : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (stepCirc p).code)
    (encPair encUnary encUnary) encCode
  hstepCirc_sem : ∀ p (x : Fin (ptmSimBaseWidth M p.1) → Bool)
    (j : Fin (ptmSimClock M p.1 + 1)),
    (stepCirc p).eval interpretation x j = (ptmStepQueryFn M (p, List.ofFn x)).getD j.val false
  finalCirc : (n : ℕ) → Circuits.Circuit signature (ptmSimBaseWidth M n) 1
  hfinalCirc_pt : ComputableInPolyTime (fun n : ℕ ↦ (finalCirc n).code) encUnary encCode
  hfinalCirc_sem : ∀ n (x : Fin (ptmSimBaseWidth M n) → Bool) (j : Fin 1),
    (finalCirc n).eval interpretation x j =
      (ptmFinalAcceptFn M (n, List.ofFn x)).getD j.val false
  c_s : ℕ
  d_s : ℕ
  hM_step_ge : ∀ n t, t < ptmSimClock M n →
    (stepCirc (n, t)).code.1.length ≤ c_s * (2 * n + ptmSimClock M n + 3) ^ d_s

private def simStepBound {M : OraclePTMCode} (D : SimData M) (n : ℕ) : ℕ :=
  D.c_s * (2 * n + ptmSimClock M n + 3) ^ D.d_s

private def simBlockSize {M : OraclePTMCode} (D : SimData M) (n : ℕ) : ℕ :=
  simStepBound D n + 1 + (ptmSimClock M n + 1)

private def simStepOff {M : OraclePTMCode} (D : SimData M) (n t : ℕ) : ℕ :=
  ptmSimBaseWidth M n + t * simBlockSize D n

private def simQBase {M : OraclePTMCode} (D : SimData M) (n t : ℕ) : ℕ :=
  simStepOff D n t + simStepBound D n + 1

private def simQs {M : OraclePTMCode} (D : SimData M) (n t : ℕ) : List ℕ :=
  (List.range (ptmSimClock M n + 1)).map fun j ↦ simQBase D n t + j

private def simFinalOff {M : OraclePTMCode} (D : SimData M) (n : ℕ) : ℕ :=
  ptmSimBaseWidth M n + ptmSimClock M n * simBlockSize D n

private def simAccWire {M : OraclePTMCode} (D : SimData M) (n : ℕ) : ℕ :=
  simFinalOff D n + (D.finalCirc n).code.1.length + 1

private def simWidth {M : OraclePTMCode} (D : SimData M) (n : ℕ) : ℕ :=
  simAccWire D n + 1

private def simToLayers (gs : List GateCode) : List OracleLayer :=
  gs.map fun g ↦ OracleLayer.gates [g]

private def simStepRevCodes {M : OraclePTMCode} (D : SimData M) (n t : ℕ) : List GateCode :=
  let sc := (D.stepCirc (n, t)).code
  let m := ptmSimBaseWidth M n
  (Reversible.codes m (m + sc.1.length) sc.1).map (remapGate m (simStepOff D n t))

private def simStepCopyCodes {M : OraclePTMCode} (D : SimData M) (n t : ℕ) : List GateCode :=
  let sc := (D.stepCirc (n, t)).code
  let m := ptmSimBaseWidth M n
  (List.range (ptmSimClock M n + 1)).map fun j ↦
    (false, simQBase D n t + j,
      [shiftAbove m (simStepOff D n t) (Reversible.outQubit (m + sc.1.length) (sc.2.getD j 0))])

private def simStepOracleLayers {M : OraclePTMCode} (D : SimData M) (n t : ℕ) : List OracleLayer :=
  let a := max n 1 + ptmSimClock M n + t
  [OracleLayer.gates [(true, a, [])], OracleLayer.query [(simQs D n t, a)],
    OracleLayer.gates [(true, a, [])]]

private def simStepLayers {M : OraclePTMCode} (D : SimData M) (n t : ℕ) : List OracleLayer :=
  simToLayers (simStepRevCodes D n t) ++ simToLayers (simStepCopyCodes D n t) ++
    simStepOracleLayers D n t

private def simFinalRevCodes {M : OraclePTMCode} (D : SimData M) (n : ℕ) : List GateCode :=
  let fc := (D.finalCirc n).code
  let m := ptmSimBaseWidth M n
  (Reversible.codes m (m + fc.1.length) fc.1).map (remapGate m (simFinalOff D n))

private def simFinalOutWire {M : OraclePTMCode} (D : SimData M) (n : ℕ) : ℕ :=
  let fc := (D.finalCirc n).code
  let m := ptmSimBaseWidth M n
  shiftAbove m (simFinalOff D n) (Reversible.outQubit (m + fc.1.length) (fc.2.getD 0 0))

private def simFinalLayers {M : OraclePTMCode} (D : SimData M) (n : ℕ) : List OracleLayer :=
  simToLayers (simFinalRevCodes D n) ++
    [OracleLayer.gates [(false, simAccWire D n, [simFinalOutWire D n])]] ++
    simToLayers (swapCodes (simAccWire D n))

private def simTailLayers {M : OraclePTMCode} (D : SimData M) (n : ℕ) : List OracleLayer :=
  (List.range (ptmSimClock M n)).flatMap (simStepLayers D n) ++ simFinalLayers D n

private def simCircuit {M : OraclePTMCode} (D : SimData M) (n : ℕ) : LayeredOracleCircuit where
  width := simWidth D n
  queryWidth := ptmSimClock M n
  layers := simToLayers (hadamardCodes (max n 1) (ptmSimClock M n)) ++ simTailLayers D n

/-! #### Polynomial-Time Uniformity -/

private lemma pt_simStepBound {M : OraclePTMCode} (D : SimData M) :
    ComputableInPolyTime (simStepBound D) encUnary encUnary := by
  have hT := computableInPolyTime_ptmSimClock M
  unfold simStepBound
  fun_prop

private lemma pt_simBlockSize {M : OraclePTMCode} (D : SimData M) :
    ComputableInPolyTime (simBlockSize D) encUnary encUnary := by
  have hT := computableInPolyTime_ptmSimClock M
  have hB := pt_simStepBound D
  unfold simBlockSize
  fun_prop

private lemma pt_simStepOff {M : OraclePTMCode} (D : SimData M) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ simStepOff D p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hm := (computableInPolyTime_ptmSimBaseWidth M).comp
    (ComputableInPolyTime.fst encUnary encUnary)
  have hS := (pt_simBlockSize D).comp (ComputableInPolyTime.fst encUnary encUnary)
  unfold simStepOff
  fun_prop

private lemma pt_simQBase {M : OraclePTMCode} (D : SimData M) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ simQBase D p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hso := pt_simStepOff D
  have hB := (pt_simStepBound D).comp (ComputableInPolyTime.fst encUnary encUnary)
  unfold simQBase
  fun_prop

private lemma pt_simFinalOff {M : OraclePTMCode} (D : SimData M) :
    ComputableInPolyTime (simFinalOff D) encUnary encUnary := by
  have hm := computableInPolyTime_ptmSimBaseWidth M
  have hT := computableInPolyTime_ptmSimClock M
  have hS := pt_simBlockSize D
  unfold simFinalOff
  fun_prop

private lemma pt_simAccWire {M : OraclePTMCode} (D : SimData M) :
    ComputableInPolyTime (simAccWire D) encUnary encUnary := by
  have hfo := pt_simFinalOff D
  have hfl : ComputableInPolyTime (fun n ↦ (D.finalCirc n).code.1.length) encUnary encUnary := by
    have h := D.hfinalCirc_pt
    fun_prop
  unfold simAccWire
  fun_prop

private lemma pt_simWidth {M : OraclePTMCode} (D : SimData M) :
    ComputableInPolyTime (simWidth D) encUnary encUnary := by
  have ha := pt_simAccWire D
  unfold simWidth
  fun_prop

private lemma pt_mkGateLayer :
    ComputableInPolyTime (fun g : GateCode ↦ OracleLayer.gates [g])
      encGateCode encOracleLayer := by
  have hwrap : ComputableInPolyTime (fun g : GateCode ↦ [g]) encGateCode (encList encGateCode) := by
    fun_prop
  have hinl : ComputableInPolyTime
      (fun gs : List GateCode ↦ (Sum.inl gs : List GateCode ⊕ List OracleSlot))
      (encList encGateCode) (encSum (encList encGateCode) (encList encOracleSlot)) :=
    ComputableInPolyTime.sumInl (encList encGateCode) (encList encOracleSlot)
  exact (hinl.comp hwrap).of_enc_eq fun _ ↦ rfl

private lemma pt_simToLayers :
    ComputableInPolyTime simToLayers (encList encGateCode) (encList encOracleLayer) :=
  ComputableInPolyTime.map pt_mkGateLayer

private lemma pt_simStepRevCodes {M : OraclePTMCode} (D : SimData M) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ simStepRevCodes D p.1 p.2)
      (encPair encUnary encUnary) (encList encGateCode) := by
  let encP := encPair encUnary encUnary
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ ↦ ptmSimBaseWidth M p.1) encP encUnary :=
    (computableInPolyTime_ptmSimBaseWidth M).comp (ComputableInPolyTime.fst encUnary encUnary)
  have hsc := D.hstepCirc_pt
  have hraw : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ Reversible.codes (ptmSimBaseWidth M p.1)
        (ptmSimBaseWidth M p.1 + (D.stepCirc p).code.1.length) (D.stepCirc p).code.1)
      encP (encList encGateCode) :=
    Reversible.computableInPolyTime_codes hm (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.mapWithInput hraw
    (computableInPolyTime_remapGate (hm.comp (ComputableInPolyTime.fst encP encGateCode))
      ((pt_simStepOff D).comp (ComputableInPolyTime.fst encP encGateCode))
      (ComputableInPolyTime.snd encP encGateCode))

private lemma pt_simStepCopyCodes {M : OraclePTMCode} (D : SimData M) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ simStepCopyCodes D p.1 p.2)
      (encPair encUnary encUnary) (encList encGateCode) := by
  let encP := encPair encUnary encUnary
  let encQ := encPair encP encUnary
  have hT : ComputableInPolyTime (fun p : ℕ × ℕ ↦ ptmSimClock M p.1) encP encUnary :=
    (computableInPolyTime_ptmSimClock M).comp (ComputableInPolyTime.fst encUnary encUnary)
  have hrng : ComputableInPolyTime (fun p : ℕ × ℕ ↦ List.range (ptmSimClock M p.1 + 1))
      encP (encList encUnary) := by fun_prop
  refine ComputableInPolyTime.mapWithInput hrng ?_
  have hfst : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1) encQ encP :=
    ComputableInPolyTime.fst encP encUnary
  have hsnd : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.2) encQ encUnary :=
    ComputableInPolyTime.snd encP encUnary
  have hm : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ ptmSimBaseWidth M q.1.1) encQ encUnary :=
    (computableInPolyTime_ptmSimBaseWidth M).comp
      ((ComputableInPolyTime.fst encUnary encUnary).comp hfst)
  have hso : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ simStepOff D q.1.1 q.1.2) encQ encUnary :=
    (pt_simStepOff D).comp hfst
  have hqb : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ simQBase D q.1.1 q.1.2) encQ encUnary :=
    (pt_simQBase D).comp hfst
  have hsc : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ (D.stepCirc q.1).code) encQ encCode :=
    D.hstepCirc_pt.comp hfst
  have hq : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ simQBase D q.1.1 q.1.2 + q.2)
      encQ encUnary := by fun_prop
  have hout : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ ↦ Reversible.outQubit
        (ptmSimBaseWidth M q.1.1 + (D.stepCirc q.1).code.1.length)
        ((D.stepCirc q.1).code.2.getD q.2 0)) encQ encUnary := by
    unfold Reversible.outQubit
    fun_prop
  have hshift := computableInPolyTime_shiftAbove hm hso hout
  have hctrl : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ ↦
        [shiftAbove (ptmSimBaseWidth M q.1.1) (simStepOff D q.1.1 q.1.2)
          (Reversible.outQubit (ptmSimBaseWidth M q.1.1 + (D.stepCirc q.1).code.1.length)
            ((D.stepCirc q.1).code.2.getD q.2 0))]) encQ (encList encUnary) := by fun_prop
  exact (ComputableInPolyTime.const false).prod (hq.prod hctrl)

private lemma pt_simQs {M : OraclePTMCode} (D : SimData M) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ simQs D p.1 p.2)
      (encPair encUnary encUnary) (encList encUnary) := by
  let encP := encPair encUnary encUnary
  have hT : ComputableInPolyTime (fun p : ℕ × ℕ ↦ ptmSimClock M p.1) encP encUnary :=
    (computableInPolyTime_ptmSimClock M).comp (ComputableInPolyTime.fst encUnary encUnary)
  have hrng : ComputableInPolyTime (fun p : ℕ × ℕ ↦ List.range (ptmSimClock M p.1 + 1))
      encP (encList encUnary) := by fun_prop
  have hqb := (pt_simQBase D).comp (ComputableInPolyTime.fst encP encUnary)
  exact ComputableInPolyTime.mapWithInput hrng (by fun_prop)

private lemma pt_simStepOracleLayers {M : OraclePTMCode} (D : SimData M) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ simStepOracleLayers D p.1 p.2)
      (encPair encUnary encUnary) (encList encOracleLayer) := by
  let encP := encPair encUnary encUnary
  have hT : ComputableInPolyTime (fun p : ℕ × ℕ ↦ ptmSimClock M p.1) encP encUnary :=
    (computableInPolyTime_ptmSimClock M).comp (ComputableInPolyTime.fst encUnary encUnary)
  have ha : ComputableInPolyTime (fun p : ℕ × ℕ ↦ max p.1 1 + ptmSimClock M p.1 + p.2)
      encP encUnary := by fun_prop
  have hH : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ OracleLayer.gates [(true, max p.1 1 + ptmSimClock M p.1 + p.2, [])])
      encP encOracleLayer :=
    pt_mkGateLayer.comp ((ComputableInPolyTime.const true).prod
      (ha.prod (ComputableInPolyTime.const [])))
  have hQ : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ OracleLayer.query [(simQs D p.1 p.2, max p.1 1 + ptmSimClock M p.1 + p.2)])
      encP encOracleLayer := by
    have hslot : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ [(simQs D p.1 p.2, max p.1 1 + ptmSimClock M p.1 + p.2)])
        encP (encList encOracleSlot) := by
      have h1 : ComputableInPolyTime
          (fun p : ℕ × ℕ ↦ (simQs D p.1 p.2, max p.1 1 + ptmSimClock M p.1 + p.2))
          encP encOracleSlot := (pt_simQs D).prod ha
      fun_prop
    have hinr : ComputableInPolyTime
        (fun ss : List OracleSlot ↦ (Sum.inr ss : List GateCode ⊕ List OracleSlot))
        (encList encOracleSlot) (encSum (encList encGateCode) (encList encOracleSlot)) :=
      ComputableInPolyTime.sumInr (encList encGateCode) (encList encOracleSlot)
    exact (hinr.comp hslot).of_enc_eq fun _ ↦ rfl
  exact hH.cons' (hQ.cons' (hH.cons' (ComputableInPolyTime.const [])))

private lemma pt_simStepLayers {M : OraclePTMCode} (D : SimData M) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ simStepLayers D p.1 p.2)
      (encPair encUnary encUnary) (encList encOracleLayer) := by
  have h1 := pt_simToLayers.comp (pt_simStepRevCodes D)
  have h2 := pt_simToLayers.comp (pt_simStepCopyCodes D)
  have h3 := pt_simStepOracleLayers D
  unfold simStepLayers
  fun_prop

private lemma pt_simFinalRevCodes {M : OraclePTMCode} (D : SimData M) :
    ComputableInPolyTime (simFinalRevCodes D) encUnary (encList encGateCode) := by
  have hm := computableInPolyTime_ptmSimBaseWidth M
  have hfc := D.hfinalCirc_pt
  have hraw : ComputableInPolyTime
      (fun n ↦ Reversible.codes (ptmSimBaseWidth M n)
        (ptmSimBaseWidth M n + (D.finalCirc n).code.1.length) (D.finalCirc n).code.1)
      encUnary (encList encGateCode) :=
    Reversible.computableInPolyTime_codes hm (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.mapWithInput hraw
    (computableInPolyTime_remapGate (hm.comp (ComputableInPolyTime.fst encUnary encGateCode))
      ((pt_simFinalOff D).comp (ComputableInPolyTime.fst encUnary encGateCode))
      (ComputableInPolyTime.snd encUnary encGateCode))

private lemma pt_simFinalOutWire {M : OraclePTMCode} (D : SimData M) :
    ComputableInPolyTime (simFinalOutWire D) encUnary encUnary := by
  have hm := computableInPolyTime_ptmSimBaseWidth M
  have hfc := D.hfinalCirc_pt
  have hout : ComputableInPolyTime
      (fun n ↦ Reversible.outQubit (ptmSimBaseWidth M n + (D.finalCirc n).code.1.length)
        ((D.finalCirc n).code.2.getD 0 0)) encUnary encUnary := by
    unfold Reversible.outQubit
    fun_prop
  exact computableInPolyTime_shiftAbove hm (pt_simFinalOff D) hout

private lemma pt_simFinalLayers {M : OraclePTMCode} (D : SimData M) :
    ComputableInPolyTime (simFinalLayers D) encUnary (encList encOracleLayer) := by
  have h1 := pt_simToLayers.comp (pt_simFinalRevCodes D)
  have hacc := pt_simAccWire D
  have hout := pt_simFinalOutWire D
  have hcopy : ComputableInPolyTime
      (fun n ↦ [OracleLayer.gates [(false, simAccWire D n, [simFinalOutWire D n])]])
      encUnary (encList encOracleLayer) := by
    have hctrl : ComputableInPolyTime (fun n ↦ [simFinalOutWire D n]) encUnary (encList encUnary) :=
      by fun_prop
    have hg : ComputableInPolyTime
        (fun n ↦ ((false, simAccWire D n, [simFinalOutWire D n]) : GateCode))
        encUnary encGateCode :=
      (ComputableInPolyTime.const false).prod (hacc.prod hctrl)
    have hl := pt_mkGateLayer.comp hg
    fun_prop
  have hsw : ComputableInPolyTime (fun n ↦ swapCodes (simAccWire D n)) encUnary
      (encList encGateCode) := by
    simp only [swapCodes, swapWireCodes]
    fun_prop
  have h3 := pt_simToLayers.comp hsw
  unfold simFinalLayers
  fun_prop

private lemma pt_simCircuit {M : OraclePTMCode} (D : SimData M) :
    ComputableInPolyTime (simCircuit D) encUnary encLayeredOracleCircuit := by
  have hT := computableInPolyTime_ptmSimClock M
  have hhad : ComputableInPolyTime
      (fun n ↦ simToLayers (hadamardCodes (max n 1) (ptmSimClock M n)))
      encUnary (encList encOracleLayer) :=
    pt_simToLayers.comp (computableInPolyTime_hadamardCodes (by fun_prop) hT)
  have hloop : ComputableInPolyTime
      (fun n ↦ (List.range (ptmSimClock M n)).flatMap (simStepLayers D n))
      encUnary (encList encOracleLayer) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hT)
      (pt_simStepLayers D)
  have hfin := pt_simFinalLayers D
  have hlayers : ComputableInPolyTime (fun n ↦ (simCircuit D n).layers)
      encUnary (encList encOracleLayer) := by
    unfold simCircuit simTailLayers
    fun_prop
  exact ((pt_simWidth D).prod (hT.prod hlayers)).of_enc_eq fun _ ↦ rfl

/-! #### Well-Formedness -/

private lemma simStepOff_add_blockSize_le {M : OraclePTMCode} (D : SimData M) (n t : ℕ)
    (ht : t < ptmSimClock M n) :
    simStepOff D n t + simBlockSize D n ≤ simFinalOff D n := by
  unfold simStepOff simFinalOff
  have : (t + 1) * simBlockSize D n ≤ ptmSimClock M n * simBlockSize D n :=
    Nat.mul_le_mul_right (simBlockSize D n) (by omega)
  nlinarith

private lemma isClassical_simStepRevCodes {M : OraclePTMCode} (D : SimData M) (n t : ℕ)
    (ht : t < ptmSimClock M n) :
    IsClassical (simWidth D n) (simStepRevCodes D n t) := by
  have hG := D.hM_step_ge n t ht
  have hso := simStepOff_add_blockSize_le D n t ht
  refine isClassical_map_remapGate (G := (D.stepCirc (n, t)).code.1.length + 1)
    (by unfold simStepOff; omega) ?_
    (Reversible.isClassical_codes le_rfl (by omega))
  unfold simWidth simAccWire simBlockSize simStepBound at *; omega

private lemma isClassical_simStepCopyCodes {M : OraclePTMCode} (D : SimData M) (n t : ℕ)
    (ht : t < ptmSimClock M n) :
    IsClassical (simWidth D n) (simStepCopyCodes D n t) := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  have hj_lt : j < ptmSimClock M n + 1 := List.mem_range.mp hj
  have hG := D.hM_step_ge n t ht
  have hso := simStepOff_add_blockSize_le D n t ht
  set src := shiftAbove (ptmSimBaseWidth M n) (simStepOff D n t)
    (Reversible.outQubit (ptmSimBaseWidth M n + (D.stepCirc (n, t)).code.1.length)
      ((D.stepCirc (n, t)).code.2.getD j 0))
  have hsrc_lt : src < simQBase D n t := by
    have hout_le : Reversible.outQubit
        (ptmSimBaseWidth M n + (D.stepCirc (n, t)).code.1.length)
        ((D.stepCirc (n, t)).code.2.getD j 0) ≤
        ptmSimBaseWidth M n + (D.stepCirc (n, t)).code.1.length := Nat.min_le_left _ _
    dsimp only [src]; unfold simQBase shiftAbove simStepBound simStepOff at *
    split_ifs <;> omega
  have hdst_lt : simQBase D n t + j < simWidth D n := by
    unfold simWidth simAccWire simQBase simBlockSize at *; omega
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true]
    omega
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> omega

private lemma isClassical_simFinalRevCodes {M : OraclePTMCode} (D : SimData M) (n : ℕ) :
    IsClassical (simWidth D n) (simFinalRevCodes D n) :=
  isClassical_map_remapGate (G := (D.finalCirc n).code.1.length + 1)
    (by unfold simFinalOff; omega) (by unfold simWidth simAccWire; omega)
    (Reversible.isClassical_codes le_rfl (by omega))

private lemma simFinalOutWire_lt_accWire {M : OraclePTMCode} (D : SimData M) (n : ℕ) :
    simFinalOutWire D n < simAccWire D n := by
  have hout_le : Reversible.outQubit
      (ptmSimBaseWidth M n + (D.finalCirc n).code.1.length)
      ((D.finalCirc n).code.2.getD 0 0) ≤
      ptmSimBaseWidth M n + (D.finalCirc n).code.1.length := Nat.min_le_left _ _
  unfold simFinalOutWire simAccWire shiftAbove simFinalOff at *
  dsimp only
  split_ifs <;> omega

private lemma wellFormed_simCircuit {M : OraclePTMCode} (D : SimData M) (n : ℕ) :
    (simCircuit D n).WellFormed n := by
  have hm := ptmSimBaseWidth_eq M n
  rw [LayeredOracleCircuit.wellFormed_iff]
  refine ⟨by dsimp only [simCircuit, simWidth, simAccWire, simFinalOff]; omega,
    by dsimp only [simCircuit, simWidth, simAccWire]; omega, fun L hL ↦ ?_⟩
  unfold simCircuit simTailLayers at hL
  rw [List.mem_append, List.mem_append] at hL
  rcases hL with hhad | hsteps | hfin
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hhad
    rw [OracleLayer.wellFormed_gates_iff]
    refine wellFormedGateLayer_singleton (wellFormed_hadamardCodes ?_ g hg)
    dsimp only [simCircuit, simWidth, simAccWire, simFinalOff]; omega
  · obtain ⟨t, ht, hL'⟩ := List.mem_flatMap.mp hsteps
    have ht_lt : t < ptmSimClock M n := List.mem_range.mp ht
    unfold simStepLayers at hL'
    rw [List.mem_append, List.mem_append] at hL'
    rcases hL' with (hrev | hcopy) | horacle
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hrev
      rw [OracleLayer.wellFormed_gates_iff]
      exact wellFormedGateLayer_singleton (isClassical_simStepRevCodes D n t ht_lt g hg).2
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcopy
      rw [OracleLayer.wellFormed_gates_iff]
      exact wellFormedGateLayer_singleton (isClassical_simStepCopyCodes D n t ht_lt g hg).2
    · unfold simStepOracleLayers at horacle
      have ha_lt : max n 1 + ptmSimClock M n + t < simWidth D n := by
        dsimp only [simWidth, simAccWire, simFinalOff]; omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at horacle
      rcases horacle with rfl | rfl | rfl
      · rw [OracleLayer.wellFormed_gates_iff]
        exact wellFormedGateLayer_singleton (g := (true, max n 1 + ptmSimClock M n + t, []))
          ⟨ha_lt, rfl⟩
      · rw [OracleLayer.wellFormed_query_iff]
        have hso := simStepOff_add_blockSize_le D n t ht_lt
        refine ⟨fun s hs ↦ by
          simp only [List.mem_singleton] at hs; subst hs; simp [simQs, simCircuit], ?_, ?_⟩
        · simp only [List.flatMap_singleton, List.nodup_cons]
          refine ⟨?_, ?_⟩
          · intro hmem
            obtain ⟨j, _, hj⟩ := List.mem_map.mp hmem
            unfold simQBase simStepOff at hj; omega
          · exact List.nodup_range.map (fun _ _ h ↦ by omega)
        · intro s hs q hq
          simp only [List.mem_singleton] at hs; subst hs
          simp only [simQs, List.mem_cons, List.mem_map, List.mem_range] at hq
          rcases hq with rfl | ⟨j, hj, rfl⟩
          · exact ha_lt
          · dsimp only [simCircuit, simWidth, simAccWire, simQBase, simBlockSize] at *; omega
      · rw [OracleLayer.wellFormed_gates_iff]
        exact wellFormedGateLayer_singleton (g := (true, max n 1 + ptmSimClock M n + t, []))
          ⟨ha_lt, rfl⟩
  · unfold simFinalLayers at hfin
    rw [List.mem_append, List.mem_append] at hfin
    rcases hfin with (hrev | hcopy) | hsw
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hrev
      rw [OracleLayer.wellFormed_gates_iff]
      exact wellFormedGateLayer_singleton (isClassical_simFinalRevCodes D n g hg).2
    · simp only [List.mem_singleton] at hcopy; subst hcopy
      rw [OracleLayer.wellFormed_gates_iff]
      refine wellFormedGateLayer_singleton
        (g := (false, simAccWire D n, [simFinalOutWire D n])) ⟨by simp, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
          List.nodup_nil, and_true]
        have := simFinalOutWire_lt_accWire D n; omega
      · intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        have := simFinalOutWire_lt_accWire D n
        rcases hq with rfl | rfl <;> (dsimp only [simCircuit, simWidth]; omega)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hsw
      rw [OracleLayer.wellFormed_gates_iff]
      refine wellFormedGateLayer_singleton
        (isClassical_swapCodes (N := simWidth D n)
          (by dsimp only [simAccWire, simFinalOff]; omega)
          (by unfold simWidth; omega) g hg).2

/-! #### Exact Acceptance-Probability Semantics -/

/-- Branch invariant after `t ≤ T n` steps for a fixed coin string `r`. -/
private def SimStepInv {M : OraclePTMCode} (D : SimData M) (x coins fullAns : List Bool) (t : ℕ)
    (Y : Fin (simWidth D x.length) → Bool) : Prop :=
  let n := x.length
  let T := ptmSimClock M n
  (∀ i < n, readBit Y i = x.getD i false) ∧
  (∀ i, n ≤ i → i < max n 1 → readBit Y i = false) ∧
  (∀ i < T, readBit Y (max n 1 + i) = coins.getD i false) ∧
  (∀ i < t, readBit Y (max n 1 + T + i) = fullAns.getD i false) ∧
  (∀ i, t ≤ i → i < T → readBit Y (max n 1 + T + i) = false) ∧
  (∀ q, simStepOff D n t ≤ q → readBit Y q = false)

private lemma bits_parts_of_simStepInv {M : OraclePTMCode} (D : SimData M)
    {x coins fullAns : List Bool} {t : ℕ} {Y : Fin (simWidth D x.length) → Bool}
    (hcoins_len : coins.length = ptmSimClock M x.length)
    (ht : t ≤ ptmSimClock M x.length) (hinv : SimStepInv D x coins fullAns t Y) :
    let n := x.length
    let T := ptmSimClock M n
    let m := ptmSimBaseWidth M n
    let bits := List.ofFn fun i : Fin m ↦ readBit Y i.val
    bits.take n = x ∧
    (bits.drop (max n 1)).take T = coins ∧
    pairSlice ((bits.drop (max n 1)).take T) ((bits.drop (max n 1 + T)).take T) t =
      pairSlice coins fullAns t := by
  intro n T m bits
  change coins.length = T at hcoins_len
  change t ≤ T at ht
  have hbits_len : bits.length = m := by simp [bits]
  have hm_eq : m = max n 1 + 2 * T := ptmSimBaseWidth_eq M n
  have hx_eq : bits.take n = x := by
    refine List.ext_getElem (by rw [List.length_take, hbits_len, hm_eq]; omega) ?_
    intro i hi1 hi2
    have hi_lt : i < n := by omega
    rw [List.getElem_take]
    simp only [bits, List.getElem_ofFn]
    rw [hinv.1 i hi_lt, List.getD_eq_getElem _ _ hi2]
  have hcoins_eq : (bits.drop (max n 1)).take T = coins := by
    refine List.ext_getElem
      (by rw [List.length_take, List.length_drop, hbits_len, hcoins_len, hm_eq]; omega) ?_
    intro i hi1 hi2
    have hi_lt : i < T := by omega
    rw [List.getElem_take, List.getElem_drop]
    simp only [bits, List.getElem_ofFn]
    rw [hinv.2.2.1 i hi_lt, List.getD_eq_getElem _ _ hi2]
  have hps_eq : pairSlice ((bits.drop (max n 1)).take T)
        ((bits.drop (max n 1 + T)).take T) t = pairSlice coins fullAns t := by
    rw [hcoins_eq, pairSlice_eq, pairSlice_eq]
    refine List.map_congr_left fun i hi ↦ ?_
    have hi_lt : i < t := List.mem_range.mp hi
    congr 1
    have hi_len : i < ((bits.drop (max n 1 + T)).take T).length := by
      rw [List.length_take, List.length_drop, hbits_len, hm_eq]; omega
    rw [List.getD_eq_getElem _ _ hi_len, List.getElem_take, List.getElem_drop]
    simp only [bits, List.getElem_ofFn]
    exact hinv.2.2.2.1 i hi_lt
  exact ⟨hx_eq, hcoins_eq, hps_eq⟩

private lemma simStep_one_ket {M : OraclePTMCode} (D : SimData M) (O : Oracle) (x : List Bool)
    (r : Fin (ptmSimClock M x.length) → Bool)
    {t : ℕ} (ht : t < ptmSimClock M x.length) {Y : Fin (simWidth D x.length) → Bool}
    (hY_inv : SimStepInv D x (List.ofFn r)
      (coinOracleAnsFrom M.machine O (FiniteConfig.init M.machine.initial x) (List.ofFn r))
      t Y) :
    ∃ Y' : Fin (simWidth D x.length) → Bool,
      LayeredOracleCircuit.runLayers (simWidth D x.length) O (simStepLayers D x.length t) (ket Y) =
        ket Y' ∧
      SimStepInv D x (List.ofFn r)
        (coinOracleAnsFrom M.machine O (FiniteConfig.init M.machine.initial x) (List.ofFn r))
        (t + 1) Y' := by
  have hm_eq : ptmSimBaseWidth M x.length = max x.length 1 + 2 * ptmSimClock M x.length :=
    ptmSimBaseWidth_eq M x.length
  let coins : List Bool := List.ofFn r
  let fullAns : List Bool :=
    coinOracleAnsFrom M.machine O (FiniteConfig.init M.machine.initial x) coins
  have hcoins_len : coins.length = ptmSimClock M x.length := by simp [coins]
  unfold simStepLayers simToLayers
  rw [LayeredOracleCircuit.runLayers_append, LayeredOracleCircuit.runLayers_append,
    runLayers_map_singleton_gates, runLayers_map_singleton_gates,
    Quantum.Circuit.eval_ofCodes_ket (isClassical_simStepRevCodes D x.length t ht),
    Quantum.Circuit.eval_ofCodes_ket (isClassical_simStepCopyCodes D x.length t ht)]
  let Y₁ := classicalRun (simStepRevCodes D x.length t) Y
  let Y₂ := classicalRun (simStepCopyCodes D x.length t) Y₁
  have hG : (D.stepCirc (x.length, t)).code.1.length ≤ simStepBound D x.length :=
    D.hM_step_ge x.length t ht
  have hso := simStepOff_add_blockSize_le D x.length t ht
  have hrev_spec := readBit_classicalRun_remap_codes
    (m := ptmSimBaseWidth M x.length) (off := simStepOff D x.length t)
    (W := simWidth D x.length) (gates := (D.stepCirc (x.length, t)).code.1)
    (by unfold simStepOff; omega)
    (by unfold simWidth simAccWire simBlockSize at *; omega)
    (fun j _ ↦ hY_inv.2.2.2.2.2 (simStepOff D x.length t + j) (by omega))
  have hY₁_out (j : ℕ) (hj : j < ptmSimClock M x.length + 1) :
      readBit Y₁ (shiftAbove (ptmSimBaseWidth M x.length) (simStepOff D x.length t)
        (Reversible.outQubit (ptmSimBaseWidth M x.length + (D.stepCirc (x.length, t)).code.1.length)
          ((D.stepCirc (x.length, t)).code.2.getD j 0))) =
        (ptmStepQueryFn M ((x.length, t),
          List.ofFn fun i : Fin (ptmSimBaseWidth M x.length) ↦ readBit Y i.val)).getD j false := by
    have hout_lt : Reversible.outQubit
        (ptmSimBaseWidth M x.length + (D.stepCirc (x.length, t)).code.1.length)
        ((D.stepCirc (x.length, t)).code.2.getD j 0) <
        ptmSimBaseWidth M x.length + (D.stepCirc (x.length, t)).code.1.length + 1 := by
      unfold Reversible.outQubit; omega
    dsimp only [Y₁, simStepRevCodes]
    rw [hrev_spec.2 _ hout_lt]
    have hout_eq : (D.stepCirc (x.length, t)).code.2.getD j 0 =
        ((D.stepCirc (x.length, t)).outputs ⟨j, hj⟩).toNat := by
      cases j with
      | zero => simp [Circuits.Circuit.code, List.getD_eq_getElem?_getD]
      | succ j' =>
        simp [Circuits.Circuit.code, List.getD_eq_getElem?_getD, Nat.lt_of_succ_lt_succ hj]
    have hev : (evalCode interpretation false
          (List.ofFn fun i : Fin (ptmSimBaseWidth M x.length) ↦ readBit Y i.val)
          (D.stepCirc (x.length, t)).code.1).getD
          (Reversible.outQubit
            (ptmSimBaseWidth M x.length + (D.stepCirc (x.length, t)).code.1.length)
            ((D.stepCirc (x.length, t)).code.2.getD j 0)) false =
        evalOutput (List.ofFn fun i : Fin (ptmSimBaseWidth M x.length) ↦ readBit Y i.val)
          (D.stepCirc (x.length, t)).code.1 ((D.stepCirc (x.length, t)).outputs ⟨j, hj⟩).toNat := by
      rw [hout_eq]
      unfold evalOutput Reversible.outQubit
      have hlen : (evalCode interpretation false
          (List.ofFn fun i : Fin (ptmSimBaseWidth M x.length) ↦ readBit Y i.val)
          (D.stepCirc (x.length, t)).code.1).length =
          ptmSimBaseWidth M x.length + (D.stepCirc (x.length, t)).code.1.length := by simp
      set o := ((D.stepCirc (x.length, t)).outputs ⟨j, hj⟩).toNat
      rcases le_or_gt (ptmSimBaseWidth M x.length + (D.stepCirc (x.length, t)).code.1.length) o
        with h | h
      · rw [min_eq_left h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      · rw [min_eq_right h.le]
    rw [hev, ← Circuits.Circuit.eval_eq_evalOutput (D.stepCirc (x.length, t)) _ ⟨j, hj⟩]
    exact D.hstepCirc_sem (x.length, t) _ ⟨j, hj⟩
  have hY₂_off (q : ℕ) (hq : q < simQBase D x.length t ∨ simStepOff D x.length (t + 1) ≤ q) :
      readBit Y₂ q = readBit Y₁ q := by
    refine readBit_classicalRun_of_forall_ne (fun g hg ↦ ?_) Y₁
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj_lt : j < ptmSimClock M x.length + 1 := List.mem_range.mp hj
    change simQBase D x.length t + j ≠ q
    have hnext : simStepOff D x.length (t + 1) =
        simQBase D x.length t + (ptmSimClock M x.length + 1) := by
      dsimp only [simStepOff, simQBase, simBlockSize]; ring
    omega
  have hY₂_q (j : ℕ) (hj : j < ptmSimClock M x.length + 1) :
      readBit Y₂ (simQBase D x.length t + j) =
        (ptmStepQueryFn M ((x.length, t),
          List.ofFn fun i : Fin (ptmSimBaseWidth M x.length) ↦ readBit Y i.val)).getD j false := by
    have hmem : ((false, simQBase D x.length t + j,
        [shiftAbove (ptmSimBaseWidth M x.length) (simStepOff D x.length t)
          (Reversible.outQubit
            (ptmSimBaseWidth M x.length + (D.stepCirc (x.length, t)).code.1.length)
            ((D.stepCirc (x.length, t)).code.2.getD j 0))]) : GateCode) ∈
        simStepCopyCodes D x.length t :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    have hnd : ((simStepCopyCodes D x.length t).map target).Nodup := by
      unfold simStepCopyCodes
      rw [List.map_map]
      refine List.nodup_range.map (fun _ _ h ↦ ?_)
      simp only [Function.comp_apply, target_mk] at h
      omega
    have hread : ∀ g ∈ simStepCopyCodes D x.length t, ∀ g' ∈ simStepCopyCodes D x.length t,
        target g ∉ controls g' := by
      intro g hg g' hg'
      obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hg
      obtain ⟨j₂, _, rfl⟩ := List.mem_map.mp hg'
      simp only [target_mk, controls_mk, List.mem_singleton]
      have hout_le : Reversible.outQubit
          (ptmSimBaseWidth M x.length + (D.stepCirc (x.length, t)).code.1.length)
          ((D.stepCirc (x.length, t)).code.2.getD j₂ 0) ≤
          ptmSimBaseWidth M x.length + (D.stepCirc (x.length, t)).code.1.length :=
        Nat.min_le_left _ _
      dsimp only [shiftAbove, simQBase, simStepOff] at *
      split_ifs <;> omega
    have hres := readBit_classicalRun_of_mem
      (fun g hg ↦ by
        obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hg
        have := List.mem_range.mp hj'
        simp only [target_mk]
        dsimp only [simWidth, simAccWire, simQBase, simBlockSize] at *; omega)
      hnd hread Y₁ hmem
    have hzero_q : readBit Y₁ (simQBase D x.length t + j) = false := by
      dsimp only [Y₁, simStepRevCodes]
      rw [hrev_spec.1 (simQBase D x.length t + j) (Or.inr (by dsimp only [simQBase]; omega))]
      exact hY_inv.2.2.2.2.2 (simQBase D x.length t + j) (by dsimp only [simQBase]; omega)
    simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true,
      hzero_q, Bool.false_xor] at hres
    exact hres.trans (hY₁_out j hj)
  let a := max x.length 1 + ptmSimClock M x.length + t
  have ha_lt : a < simWidth D x.length := by
    dsimp only [a, simWidth, simAccWire, simFinalOff]; omega
  have hanot : a ∉ simQs D x.length t := by
    intro hm_in
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hm_in
    dsimp only [a, simQBase, simStepOff] at hj; omega
  have hY₂_a : Y₂ ⟨a, ha_lt⟩ = false := by
    rw [← readBit_of_lt Y₂ ha_lt,
      hY₂_off a (Or.inl (by dsimp only [a, simQBase, simStepOff]; omega))]
    dsimp only [Y₁, simStepRevCodes]
    rw [hrev_spec.1 a (Or.inl (by dsimp only [a, simStepOff]; omega))]
    exact hY_inv.2.2.2.2.1 t le_rfl ht
  dsimp only [simStepOracleLayers]
  rw [runLayers_phaseToBit O (simQs D x.length t) ha_lt hanot Y₂ hY₂_a]
  have hqs_vals : (simQs D x.length t).map (readBit Y₂) =
      ptmStepQueryFn M ((x.length, t),
        List.ofFn fun i : Fin (ptmSimBaseWidth M x.length) ↦ readBit Y i.val) := by
    refine List.ext_getElem (by simp [simQs, length_ptmStepQueryFn]) ?_
    intro j hj1 hj2
    simp only [simQs, List.getElem_map, List.getElem_range]
    rw [hY₂_q j (by simpa [simQs] using hj1), List.getD_eq_getElem _ _ hj2]
  have hparts := bits_parts_of_simStepInv D hcoins_len (by omega) hY_inv
  have hcfg_eq :
      coinReplayFrom M.machine
        (FiniteConfig.init M.machine.initial
          ((List.ofFn fun i : Fin (ptmSimBaseWidth M x.length) ↦ readBit Y i.val).take x.length))
        (pairSlice
          (((List.ofFn fun i : Fin (ptmSimBaseWidth M x.length) ↦
            readBit Y i.val).drop (max x.length 1)).take (ptmSimClock M x.length))
          (((List.ofFn fun i : Fin (ptmSimBaseWidth M x.length) ↦
            readBit Y i.val).drop (max x.length 1 + ptmSimClock M x.length)).take
            (ptmSimClock M x.length)) t) =
      coinOracleRunFrom M.machine O
        (FiniteConfig.init M.machine.initial x) (coins.take t) := by
    rw [hparts.1, hparts.2.2]
    exact coinReplayFrom_pairSlice_oracleAns M.machine O
      (FiniteConfig.init M.machine.initial x) coins t (by rw [hcoins_len]; omega)
  have hbit_eq :
      (match decodeQueryNat (lsbValue ((simQs D x.length t).map (readBit Y₂))) with
      | none => false
      | some w => O w) = fullAns.getD t false := by
    rw [hqs_vals, getD_coinOracleAnsFrom M.machine O _ coins (by rw [hcoins_len]; exact ht),
      ptmStepQueryFn_eq]
    dsimp only
    rw [hcfg_eq, show ((List.ofFn fun i : Fin (ptmSimBaseWidth M x.length) ↦
      readBit Y i.val).drop (max x.length 1)).take (ptmSimClock M x.length) = coins from
      hparts.2.1]
    split_ifs with hq
    · set w := coinPendingRequest M.machine
        (coinOracleRunFrom M.machine O (FiniteConfig.init M.machine.initial x)
          (coins.take t)) (coins.getD t false)
      have hw_len : w.length ≤ ptmSimClock M x.length := by
        have hsb := spaceBound_coinReplayFrom M.machine
          (FiniteConfig.spaceBound_init (k := M.k) (Oracle := Unit)
            M.machine.initial x 1) (pairSlice coins fullAns t)
        rw [coinReplayFrom_pairSlice_oracleAns M.machine O _ coins t
          (by rw [hcoins_len]; omega)] at hsb
        have hle := length_coinPendingRequest_le M.machine hsb (coins.getD t false)
        rw [length_pairSlice] at hle
        exact hle.trans (by omega)
      have hlsb_enc : lsbValue (w ++ [true]) = encodeQueryNat w := by
        rw [encodeQueryNat_eq_add_pow]
        induction w with
        | nil => simp [lsbValue]
        | cons b ws ih =>
          simp only [List.cons_append, lsbValue, List.length_cons, ih]
          cases b <;> simp [Bool.toNat] <;> ring
      rw [List.take_of_length_le hw_len, lsbValue_append_replicate_false, hlsb_enc,
        decodeQueryNat_encodeQueryNat]
    · have hz : lsbValue (List.replicate (ptmSimClock M x.length + 1) false) = 0 := by simp
      have hd0 : decodeQueryNat 0 = none := by
        cases h0 : decodeQueryNat 0 with
        | none => rfl
        | some w =>
          have h1 := encodeQueryNat_decodeQueryNat h0
          have h2 := encodeQueryNat_pos w
          omega
      rw [hz, hd0]
  rw [hbit_eq]
  refine ⟨Function.update Y₂ ⟨a, ha_lt⟩ (fullAns.getD t false), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hne : i ≠ a := by dsimp only [a]; omega
    rw [readBit_of_lt _ (by dsimp only [simWidth, simAccWire, simFinalOff]; omega),
      Function.update_of_ne (fun h ↦ hne (congrArg Fin.val h)), ← readBit_of_lt Y₂ _,
      hY₂_off i (Or.inl (by dsimp only [simQBase, simStepOff]; omega))]
    dsimp only [Y₁, simStepRevCodes]
    rw [hrev_spec.1 i (Or.inl (by dsimp only [simStepOff]; omega))]
    exact hY_inv.1 i hi
  · intro i h1 h2
    have hne : i ≠ a := by dsimp only [a]; omega
    rw [readBit_of_lt _ (by dsimp only [simWidth, simAccWire, simFinalOff]; omega),
      Function.update_of_ne (fun h ↦ hne (congrArg Fin.val h)), ← readBit_of_lt Y₂ _,
      hY₂_off i (Or.inl (by dsimp only [simQBase, simStepOff]; omega))]
    dsimp only [Y₁, simStepRevCodes]
    rw [hrev_spec.1 i (Or.inl (by dsimp only [simStepOff]; omega))]
    exact hY_inv.2.1 i h1 h2
  · intro i hi
    have hne : max x.length 1 + i ≠ a := by dsimp only [a]; omega
    rw [readBit_of_lt _ (by dsimp only [simWidth, simAccWire, simFinalOff]; omega),
      Function.update_of_ne (fun h ↦ hne (congrArg Fin.val h)), ← readBit_of_lt Y₂ _,
      hY₂_off _ (Or.inl (by dsimp only [simQBase, simStepOff]; omega))]
    dsimp only [Y₁, simStepRevCodes]
    rw [hrev_spec.1 _ (Or.inl (by dsimp only [simStepOff]; omega))]
    exact hY_inv.2.2.1 i hi
  · intro i hi
    by_cases hit : i = t
    · subst hit
      rw [readBit_of_lt _ ha_lt, Function.update_self]
    · have hne : max x.length 1 + ptmSimClock M x.length + i ≠ a := by dsimp only [a]; omega
      rw [readBit_of_lt _ (by dsimp only [simWidth, simAccWire, simFinalOff]; omega),
        Function.update_of_ne (fun h ↦ hne (congrArg Fin.val h)), ← readBit_of_lt Y₂ _,
        hY₂_off _ (Or.inl (by dsimp only [simQBase, simStepOff]; omega))]
      dsimp only [Y₁, simStepRevCodes]
      rw [hrev_spec.1 _ (Or.inl (by dsimp only [simStepOff]; omega))]
      exact hY_inv.2.2.2.1 i (by omega)
  · intro i h1 h2
    have hne : max x.length 1 + ptmSimClock M x.length + i ≠ a := by dsimp only [a]; omega
    rw [readBit_of_lt _ (by dsimp only [simWidth, simAccWire, simFinalOff]; omega),
      Function.update_of_ne (fun h ↦ hne (congrArg Fin.val h)), ← readBit_of_lt Y₂ _,
      hY₂_off _ (Or.inl (by dsimp only [simQBase, simStepOff]; omega))]
    dsimp only [Y₁, simStepRevCodes]
    rw [hrev_spec.1 _ (Or.inl (by dsimp only [simStepOff]; omega))]
    exact hY_inv.2.2.2.2.1 i (by omega) h2
  · intro q hq
    have hne : q ≠ a := by
      have : a < simStepOff D x.length (t + 1) := by dsimp only [a, simStepOff]; omega
      omega
    by_cases hqW : q < simWidth D x.length
    · rw [readBit_of_lt _ hqW,
        Function.update_of_ne (fun h ↦ hne (congrArg Fin.val h)), ← readBit_of_lt Y₂ hqW,
        hY₂_off q (Or.inr hq)]
      dsimp only [Y₁, simStepRevCodes]
      rw [hrev_spec.1 q (Or.inr (by
        have : simStepOff D x.length t + simStepBound D x.length ≤
            simStepOff D x.length (t + 1) := by
          dsimp only [simStepOff, simBlockSize]; nlinarith
        omega))]
      exact hY_inv.2.2.2.2.2 q (by dsimp only [simStepOff, simBlockSize] at *; nlinarith)
    · exact readBit_of_le _ (not_lt.mp hqW)

private lemma acceptProb_simCircuit {M : OraclePTMCode} (D : SimData M) (O : Oracle)
    (x : List Bool) :
    (simCircuit D x.length).acceptProb O x = M.acceptProb O x := by
  rw [LayeredOracleCircuit.acceptProb_eq, oraclePTMCode_acceptProb_eq_avg_replay,
    ← ptmSimClock_eq M x.length]
  have hm_eq : ptmSimBaseWidth M x.length = max x.length 1 + 2 * ptmSimClock M x.length :=
    ptmSimBaseWidth_eq M x.length
  have hhad_le : max x.length 1 + ptmSimClock M x.length ≤ simWidth D x.length := by
    dsimp only [simWidth, simAccWire, simFinalOff]; omega
  let initY (r : Fin (ptmSimClock M x.length) → Bool) : Fin (simWidth D x.length) → Bool :=
    glue (blockEmb (max x.length 1) hhad_le) r (inputState (simWidth D x.length) x)
  have hinitY_inj : Function.Injective initY := fun r₁ r₂ h ↦ by
    simpa [initY] using congrArg (· ∘ blockEmb (max x.length 1) hhad_le) h
  have horth : Orthonormal ℂ (fun r : Fin (ptmSimClock M x.length) → Bool ↦ ket (initY r)) :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).comp initY hinitY_inj
  have htail_ket (r : Fin (ptmSimClock M x.length) → Bool) :
      ∃ finalY : Fin (simWidth D x.length) → Bool,
        LayeredOracleCircuit.runLayers (simWidth D x.length) O (simTailLayers D x.length)
            (ket (initY r)) = ket finalY ∧
        (finalY ∈ accepting (simWidth D x.length) ↔
          (coinOracleRunFrom M.machine O (FiniteConfig.init M.machine.initial x)
            (List.ofFn r)).tapes.output = encBool true) := by
    let coins : List Bool := List.ofFn r
    let fullAns : List Bool :=
      coinOracleAnsFrom M.machine O (FiniteConfig.init M.machine.initial x) coins
    have hcoins_len : coins.length = ptmSimClock M x.length := by simp [coins]
    have hloop : ∀ t ≤ ptmSimClock M x.length, ∃ Y : Fin (simWidth D x.length) → Bool,
        LayeredOracleCircuit.runLayers (simWidth D x.length) O
          ((List.range t).flatMap (simStepLayers D x.length)) (ket (initY r)) = ket Y ∧
        SimStepInv D x coins fullAns t Y := by
      intro t ht
      induction t with
      | zero =>
        refine ⟨initY r, by rw [List.range_zero, List.flatMap_nil,
          LayeredOracleCircuit.runLayers_nil], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          have hlt : i < simWidth D x.length := by
            dsimp only [simWidth, simAccWire, simFinalOff]; omega
          rw [readBit_of_lt _ hlt]
          dsimp only [initY]
          rw [glue_of_not _ _ _ (fun j h ↦ by
            have hv : j.val + max x.length 1 = i := congrArg Fin.val h
            omega),
            ← readBit_of_lt (inputState (simWidth D x.length) x) hlt]
          exact readBit_inputState (by dsimp only [simWidth, simAccWire, simFinalOff]; omega) i
        · intro i h1 h2
          have hlt : i < simWidth D x.length := by
            dsimp only [simWidth, simAccWire, simFinalOff]; omega
          rw [readBit_of_lt _ hlt]
          dsimp only [initY]
          rw [glue_of_not _ _ _ (fun j h ↦ by
            have hv : j.val + max x.length 1 = i := congrArg Fin.val h
            omega),
            ← readBit_of_lt (inputState (simWidth D x.length) x) hlt]
          exact readBit_inputState_of_le (by omega)
        · intro i hi
          have hlt : max x.length 1 + i < simWidth D x.length := by
            dsimp only [simWidth, simAccWire, simFinalOff]; omega
          rw [readBit_of_lt _ hlt]
          have hbe : (⟨max x.length 1 + i, hlt⟩ : Fin (simWidth D x.length)) =
              blockEmb (max x.length 1) hhad_le ⟨i, hi⟩ := Fin.ext (by simp [Nat.add_comm])
          dsimp only [initY]
          rw [hbe, glue_apply_emb]
          simp [coins, List.getD_eq_getElem?_getD, hi]
        · intro i hi; omega
        · intro i _ hi
          have hlt : max x.length 1 + ptmSimClock M x.length + i < simWidth D x.length := by
            dsimp only [simWidth, simAccWire, simFinalOff]; omega
          rw [readBit_of_lt _ hlt]
          dsimp only [initY]
          rw [glue_of_not _ _ _ (fun j h ↦ by
            have hv : j.val + max x.length 1 = max x.length 1 + ptmSimClock M x.length + i :=
              congrArg Fin.val h
            omega),
            ← readBit_of_lt (inputState (simWidth D x.length) x) hlt]
          exact readBit_inputState_of_le (by omega)
        · intro q hq
          by_cases hqW : q < simWidth D x.length
          · rw [readBit_of_lt _ hqW]
            dsimp only [initY]
            rw [glue_of_not _ _ _ (fun j h ↦ by
              have hv : j.val + max x.length 1 = q := congrArg Fin.val h
              dsimp only [simStepOff] at hq; omega),
              ← readBit_of_lt (inputState (simWidth D x.length) x) hqW]
            exact readBit_inputState_of_le (by dsimp only [simStepOff] at hq; omega)
          · exact readBit_of_le _ (not_lt.mp hqW)
      | succ t ih =>
        obtain ⟨Y, hY_run, hY_inv⟩ := ih (by omega)
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          LayeredOracleCircuit.runLayers_append, hY_run]
        exact simStep_one_ket D O x r ht hY_inv
    obtain ⟨Y, hY_run, hY_inv⟩ := hloop (ptmSimClock M x.length) le_rfl
    unfold simTailLayers simFinalLayers simToLayers
    rw [LayeredOracleCircuit.runLayers_append, hY_run, LayeredOracleCircuit.runLayers_append,
      LayeredOracleCircuit.runLayers_append, runLayers_map_singleton_gates,
      runLayers_map_singleton_gates, LayeredOracleCircuit.runLayers_cons,
      LayeredOracleCircuit.runLayers_nil, OracleLayer.eval_gates,
      Quantum.Circuit.eval_ofCodes_ket (isClassical_simFinalRevCodes D x.length)]
    have hcopy_cls : IsClassical (simWidth D x.length)
        [(false, simAccWire D x.length, [simFinalOutWire D x.length])] := by
      intro g hg
      simp only [List.mem_singleton] at hg; subst hg
      have := simFinalOutWire_lt_accWire D x.length
      refine ⟨rfl, by simp, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
          List.nodup_nil, and_true]
        omega
      · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> unfold simWidth <;> omega
    have hsw_cls : IsClassical (simWidth D x.length) (swapCodes (simAccWire D x.length)) :=
      isClassical_swapCodes (by dsimp only [simAccWire, simFinalOff]; omega)
        (by unfold simWidth; omega)
    rw [Quantum.Circuit.eval_ofCodes_ket hcopy_cls, Quantum.Circuit.eval_ofCodes_ket hsw_cls]
    let Y₁ := classicalRun (simFinalRevCodes D x.length) Y
    let Y₂ := classicalRun [(false, simAccWire D x.length, [simFinalOutWire D x.length])] Y₁
    let Y₃ := classicalRun (swapCodes (simAccWire D x.length)) Y₂
    refine ⟨Y₃, rfl, ?_⟩
    rw [mem_accepting (by dsimp only [simWidth, simAccWire]; omega), ← readBit_of_lt Y₃ _,
      readBit_classicalRun_swapCodes (by dsimp only [simAccWire, simFinalOff]; omega)
        (by unfold simWidth; omega)]
    have hrev_spec := readBit_classicalRun_remap_codes
      (m := ptmSimBaseWidth M x.length) (off := simFinalOff D x.length)
      (W := simWidth D x.length) (gates := (D.finalCirc x.length).code.1)
      (by dsimp only [simFinalOff]; omega)
      (by dsimp only [simWidth, simAccWire]; omega)
      (fun j _ ↦ hY_inv.2.2.2.2.2 (simFinalOff D x.length + j)
        (by dsimp only [simStepOff, simFinalOff]; omega))
    have hacc_zero : readBit Y₁ (simAccWire D x.length) = false := by
      dsimp only [Y₁, simFinalRevCodes]
      rw [hrev_spec.1 (simAccWire D x.length) (Or.inr (by dsimp only [simAccWire]; omega))]
      exact hY_inv.2.2.2.2.2 (simAccWire D x.length)
        (by dsimp only [simAccWire, simStepOff, simFinalOff]; omega)
    have hY₂_acc :
        readBit Y₂ (simAccWire D x.length) = readBit Y₁ (simFinalOutWire D x.length) := by
      simp [Y₂, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
        show simAccWire D x.length < simWidth D x.length by unfold simWidth; omega, hacc_zero]
    rw [hY₂_acc]
    have hout_lt : Reversible.outQubit
        (ptmSimBaseWidth M x.length + (D.finalCirc x.length).code.1.length)
        ((D.finalCirc x.length).code.2.getD 0 0) <
        ptmSimBaseWidth M x.length + (D.finalCirc x.length).code.1.length + 1 := by
      unfold Reversible.outQubit; omega
    dsimp only [Y₁, simFinalRevCodes, simFinalOutWire]
    rw [hrev_spec.2 _ hout_lt]
    have hout_eq : (D.finalCirc x.length).code.2.getD 0 0 =
        ((D.finalCirc x.length).outputs 0).toNat := by
      simp [Circuits.Circuit.code, List.getD_eq_getElem?_getD]
    have hev : (evalCode interpretation false
          (List.ofFn fun i : Fin (ptmSimBaseWidth M x.length) ↦ readBit Y i.val)
          (D.finalCirc x.length).code.1).getD
          (Reversible.outQubit
            (ptmSimBaseWidth M x.length + (D.finalCirc x.length).code.1.length)
            ((D.finalCirc x.length).code.2.getD 0 0)) false =
        (D.finalCirc x.length).eval interpretation
          (fun i : Fin (ptmSimBaseWidth M x.length) ↦ readBit Y i.val) 0 := by
      rw [Circuits.Circuit.eval_eq_evalOutput, hout_eq]
      unfold evalOutput Reversible.outQubit
      have hlen : (evalCode interpretation false
          (List.ofFn fun i : Fin (ptmSimBaseWidth M x.length) ↦ readBit Y i.val)
          (D.finalCirc x.length).code.1).length =
          ptmSimBaseWidth M x.length + (D.finalCirc x.length).code.1.length := by simp
      set o := ((D.finalCirc x.length).outputs 0).toNat
      rcases le_or_gt
        (ptmSimBaseWidth M x.length + (D.finalCirc x.length).code.1.length) o with h | h
      · rw [min_eq_left h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      · rw [min_eq_right h.le]
    rw [hev, D.hfinalCirc_sem x.length _ 0]
    have hparts := bits_parts_of_simStepInv D hcoins_len le_rfl hY_inv
    rw [ptmFinalAcceptFn_eq]
    dsimp only
    rw [hparts.1, hparts.2.2,
      coinReplayFrom_pairSlice_oracleAns M.machine O _ coins (ptmSimClock M x.length)
        (by rw [hcoins_len]),
      List.take_of_length_le (by rw [hcoins_len])]
    dsimp only [coins]
    exact decide_eq_true_iff
  unfold simCircuit simToLayers
  rw [LayeredOracleCircuit.runLayers_append, runLayers_map_singleton_gates,
    eval_hadamardCodes_ket hhad_le (inputState (simWidth D x.length) x) (fun i ↦ by
      have hi : x.length ≤ (blockEmb (max x.length 1) hhad_le i : ℕ) := by simp; omega
      rw [← readBit_fin (inputState (simWidth D x.length) x), readBit_inputState_of_le hi]),
    ← runLayersIsometry_apply]
  have hU_prob (r : Fin (ptmSimClock M x.length) → Bool) :
      measureProb (runLayersIsometry (simWidth D x.length) O (simTailLayers D x.length)
          (ket (initY r))) (accepting (simWidth D x.length)) =
        if (coinOracleRunFrom M.machine O (FiniteConfig.init M.machine.initial x)
            (List.ofFn r)).tapes.output = encBool true then 1 else 0 := by
    obtain ⟨finalY, hrun, hacc⟩ := htail_ket r
    rw [runLayersIsometry_apply, hrun, measureProb_ket]
    exact if_congr hacc rfl rfl
  rw [measureProb_map_sum_orthonormal
    (runLayersIsometry (simWidth D x.length) O (simTailLayers D x.length))
    horth _ (accepting (simWidth D x.length))
    (fun r ↦ (coinOracleRunFrom M.machine O (FiniteConfig.init M.machine.initial x)
      (List.ofFn r)).tapes.output = encBool true)
    (fun r hr ↦ by rw [hU_prob]; simp only [hr, ↓reduceIte])
    (fun r hr ↦ by rw [hU_prob]; simp only [hr, ↓reduceIte])]
  have hs : ‖((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ ptmSimClock M x.length‖ ^ 2 =
      (1 : ℝ) / (2 : ℝ) ^ ptmSimClock M x.length := by
    rw [norm_pow, ← pow_mul, mul_comm, pow_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_pow, Real.sq_sqrt (by norm_num), one_div, inv_pow]
  simp only [hs, Finset.sum_const, nsmul_eq_mul]
  ring

end SimLayout

/-! ### Part 3: Headline Relativized Containment -/

/-- Uniform layered quantum oracle circuit simulating an `OraclePTMCode` with exact acceptance
probability on every oracle `O` and every input `x`. -/
theorem exists_uniformOracleCircuitFamily_of_oraclePTMCode (M : OraclePTMCode) :
    ∃ F : UniformOracleCircuitFamily, ∀ O x, F.acceptProb O x = M.acceptProb O x := by
  have hstep_in : ComputableInPolyTime (fun p : ℕ × ℕ ↦ ptmSimBaseWidth M p.1)
      (encPair encUnary encUnary) encUnary :=
    (computableInPolyTime_ptmSimBaseWidth M).comp (ComputableInPolyTime.fst encUnary encUnary)
  have hstep_out : ComputableInPolyTime (fun p : ℕ × ℕ ↦ ptmSimClock M p.1 + 1)
      (encPair encUnary encUnary) encUnary := by
    have h := (computableInPolyTime_ptmSimClock M).comp
      (ComputableInPolyTime.fst encUnary encUnary)
    fun_prop
  obtain ⟨stepCirc, hstepCirc_pt, hstepCirc_sem⟩ :=
    Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily
      hstep_in hstep_out (computableInPolyTime_ptmStepQueryFn M)
  obtain ⟨finalCirc, hfinalCirc_pt, hfinalCirc_sem⟩ :=
    Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily
      (computableInPolyTime_ptmSimBaseWidth M) (ComputableInPolyTime.const 1)
      (computableInPolyTime_ptmFinalAcceptFn M)
  have hstep_len_pt : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (stepCirc p).code.1.length)
      (encPair encUnary encUnary) encUnary := by fun_prop
  obtain ⟨c_s, d_s, hc_s⟩ := hstep_len_pt.polyBounded.exists_le
  let D : SimData M :=
    { stepCirc := stepCirc
      hstepCirc_pt := hstepCirc_pt
      hstepCirc_sem := hstepCirc_sem
      finalCirc := finalCirc
      hfinalCirc_pt := hfinalCirc_pt
      hfinalCirc_sem := hfinalCirc_sem
      c_s := c_s
      d_s := d_s
      hM_step_ge := fun n t ht ↦ by
        have h1 := hc_s (n, t)
        have hlen : (encPair encUnary encUnary (n, t)).length + 1 ≤
            2 * n + ptmSimClock M n + 3 := by
          simp only [length_encPair, encUnary_apply, List.length_replicate]
          omega
        exact h1.trans (Nat.mul_le_mul_left c_s (Nat.pow_le_pow_left hlen d_s)) }
  exact ⟨⟨simCircuit D, pt_simCircuit D, wellFormed_simCircuit D⟩,
    fun O x ↦ by rw [UniformOracleCircuitFamily.acceptProb_eq]; exact acceptProb_simCircuit D O x⟩

/-- Every relativized bounded-error probabilistic polynomial-time promise problem is solvable in
relativized `PromiseBQP` (`PromiseBPP^O ⊆ PromiseBQP^O`, `oracle-implications.tex:153-168`). -/
theorem PromiseBPPOracle_subset_PromiseBQPOracle (O : Oracle) :
    PromiseBPPOracle O ⊆ PromiseBQPOracle O := by
  intro L hL
  obtain ⟨M, hM, hyes, hno⟩ := mem_PromiseBPPOracle_iff.mp hL
  obtain ⟨ptm, hptm⟩ := exists_oraclePTMCode_of_isOraclePPTOn hM
  obtain ⟨F, hF⟩ := exists_uniformOracleCircuitFamily_of_oraclePTMCode ptm
  refine mem_PromiseBQPOracle_iff.mpr ⟨F, ?_, ?_⟩
  · intro x hx
    rw [hF O x, ← hptm O x]
    exact hyes x hx
  · intro x hx
    rw [hF O x, ← hptm O x]
    exact hno x hx

end Papers.arxiv_2608_19158
