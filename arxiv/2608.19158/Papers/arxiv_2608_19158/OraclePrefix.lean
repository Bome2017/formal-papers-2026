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

public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import Papers.arxiv_2608_19158.OracleComparator
public import Papers.arxiv_2608_19158.SlotRegularity
public import Papers.arxiv_2608_19158.UniversalPromiseProblems

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Data.List.GetD

/-!
# Prefix Interval-Weight Oracle Circuit (`prefixIntervalCircuit`)

This module constructs `prefixIntervalCircuit C x r j aBits bBits`, which truncates a layered
quantum oracle circuit `C` immediately before its `r`-th oracle query round (on input `x`) and
appends two polylogarithmic-depth binary comparators (`ltTreeLayers`) testing whether parallel
query slot `j` lies in the index interval `[a, b)`. Its exact acceptance probability equals the
interval sum of `slotRoundIndexWeight` for round `r` and slot `j` (`claim:approx_set_sum` in
`oracle-implications.tex:87-101`), with additive depth overhead `O(log(C.queryWidth + 1))` and
polynomial-time uniform generation under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_19158.shiftOracleSlot`, `shiftOracleLayer`, `padBlock`, `queryPositions`.
* `Papers.arxiv_2608_19158.prefixIntervalCircuit`.

## Main results

* `Papers.arxiv_2608_19158.wellFormed_prefixIntervalCircuit`
* `Papers.arxiv_2608_19158.depth_prefixIntervalCircuit_le`
* `Papers.arxiv_2608_19158.queryRounds_prefixIntervalCircuit_le`
* `Papers.arxiv_2608_19158.maxParallelSlots_prefixIntervalCircuit_le`
* `Papers.arxiv_2608_19158.acceptProb_prefixIntervalCircuit`
* `Papers.arxiv_2608_19158.computableInPolyTime_prefixIntervalCircuit`
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.Quantum Cslib.BitString Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Shifted Oracle Layers and Block-Padded States -/

/-- Shift every wire index in an `OracleSlot` by `o`. -/
@[expose] def shiftOracleSlot (o : ℕ) (s : OracleSlot) : OracleSlot :=
  (s.1.map (· + o), s.2 + o)

/-- Shift every wire index in an `OracleLayer` by `o`. -/
@[expose] def shiftOracleLayer (o : ℕ) : OracleLayer → OracleLayer
  | .gates gs => .gates (gs.map (GateCode.shift o))
  | .query slots => .query (slots.map (shiftOracleSlot o))

lemma shiftOracleLayer_gates (o : ℕ) (gs : List GateCode) :
    shiftOracleLayer o (.gates gs) = .gates (gs.map (GateCode.shift o)) := rfl

lemma shiftOracleLayer_query (o : ℕ) (slots : List OracleSlot) :
    shiftOracleLayer o (.query slots) = .query (slots.map (shiftOracleSlot o)) := rfl

lemma shiftOracleLayer_eq (o : ℕ) (L : OracleLayer) :
    shiftOracleLayer o L = match L with
      | .gates gs => .gates (gs.map (GateCode.shift o))
      | .query slots => .query (slots.map (shiftOracleSlot o)) := by
  cases L <;> rfl

lemma wellFormed_shiftOracleLayer {W m o totalW : ℕ} (hle : o + W ≤ totalW)
    {L : OracleLayer} (hL : L.WellFormed W m) :
    (shiftOracleLayer o L).WellFormed totalW m := by
  cases L with
  | gates gs =>
    rw [OracleLayer.wellFormed_gates_iff, wellFormedGateLayer_iff] at hL
    rw [shiftOracleLayer, OracleLayer.wellFormed_gates_iff, wellFormedGateLayer_iff]
    refine ⟨fun g hg ↦ ?_, ?_⟩
    · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
      exact GateCode.WellFormed.shift hle (hL.1 g₀ hg₀)
    · rw [List.flatMap_map]
      have hfeq : ∀ xs : List GateCode,
          (xs.flatMap fun g ↦ gateCodeWires (g.shift o)) =
            (xs.flatMap gateCodeWires).map (· + o) := fun xs ↦ by
        induction xs with
        | nil => rfl
        | cons g gs ih =>
          rcases g with ⟨b, t, cs⟩
          rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih, GateCode.shift,
            gateCodeWires_eq, gateCodeWires_eq]
          rfl
      rw [hfeq gs]
      exact hL.2.map fun a b hab ↦ by omega
  | query slots =>
    rw [OracleLayer.wellFormed_query_iff] at hL
    rw [shiftOracleLayer, OracleLayer.wellFormed_query_iff]
    rcases hL with ⟨hlen, hnd, hlt⟩
    refine ⟨fun s hs ↦ ?_, ?_, fun s hs q hq ↦ ?_⟩
    · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
      simp [shiftOracleSlot, hlen s₀ hs₀]
    · rw [List.flatMap_map]
      have hfeq : ∀ xs : List OracleSlot,
          (xs.flatMap fun s ↦ (shiftOracleSlot o s).2 :: (shiftOracleSlot o s).1) =
            (xs.flatMap fun s ↦ s.2 :: s.1).map (· + o) := fun xs ↦ by
        induction xs with
        | nil => rfl
        | cons s ss ih =>
          rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih]
          rfl
      rw [hfeq slots]
      exact hnd.map fun a b hab ↦ by omega
    · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
      simp only [shiftOracleSlot, List.mem_cons, List.mem_map] at hq
      rcases hq with rfl | ⟨q₀, hq₀, rfl⟩
      · have := hlt s₀ hs₀ s₀.2 (List.mem_cons_self ..); omega
      · have := hlt s₀ hs₀ q₀ (List.mem_cons_of_mem _ hq₀); omega

/-- Embed a `W`-qubit state onto the qubit block `e : Fin W ↪ Fin totalW`, with all qubits outside
the image of `e` fixed to `|0⟩`. -/
noncomputable def padBlock {W totalW : ℕ} (e : Fin W ↪ Fin totalW) (ψ : Qubits W) :
    Qubits totalW :=
  WithLp.toLp 2 fun Y ↦ if AgreeOff e Y (fun _ ↦ false) then ψ.ofLp (Y ∘ e) else 0

lemma padBlock_apply {W totalW : ℕ} (e : Fin W ↪ Fin totalW) (ψ : Qubits W)
    (Y : Fin totalW → Bool) :
    (padBlock e ψ).ofLp Y = if AgreeOff e Y (fun _ ↦ false) then ψ.ofLp (Y ∘ e) else 0 := by
  unfold padBlock; rfl

lemma eval_shiftOracleLayer_padBlock {W m o totalW : ℕ} (hle : o + W ≤ totalW)
    (O : Oracle) {L : OracleLayer} (hL : L.WellFormed W m) (ψ : Qubits W) :
    (shiftOracleLayer o L).eval totalW O (padBlock (blockEmb o hle) ψ) =
      padBlock (blockEmb o hle) (L.eval W O ψ) := by
  let e : Fin W ↪ Fin totalW := blockEmb o hle
  cases L with
  | gates gs =>
    rw [OracleLayer.wellFormed_gates_iff, wellFormedGateLayer_iff] at hL
    have hwf : ∀ g ∈ gs, g.WellFormed W := hL.1
    ext Y
    rw [shiftOracleLayer, OracleLayer.eval_gates, OracleLayer.eval_gates, padBlock_apply]
    rw [Circuit.ofCodes_map_shift hle hwf]
    simp only [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      Circuit.matrix_mapWires, padBlock_apply]
    let U : Matrix (Fin W → Bool) (Fin W → Bool) ℂ := (Circuit.ofCodes W gs).matrix
    change ∑ X : Fin totalW → Bool,
        (if AgreeOff e Y X then U (Y ∘ e) (X ∘ e) else 0) *
          (if AgreeOff e X (fun _ ↦ false) then ψ.ofLp (X ∘ e) else 0) =
      if AgreeOff e Y (fun _ ↦ false) then ∑ z : Fin W → Bool, U (Y ∘ e) z * ψ.ofLp z else 0
    by_cases hA : AgreeOff e Y (fun _ ↦ false)
    · rw [ite_eq_left hA]
      have hterm : ∀ X : Fin totalW → Bool,
          (if AgreeOff e Y X then U (Y ∘ e) (X ∘ e) else 0) *
            (if AgreeOff e X (fun _ ↦ false) then ψ.ofLp (X ∘ e) else 0) =
          if AgreeOff e X (fun _ ↦ false) then
            U (Y ∘ e) (X ∘ e) * ψ.ofLp (X ∘ e) else 0 := fun X ↦ by
        by_cases hX : AgreeOff e X (fun _ ↦ false)
        · rw [ite_eq_left (hA.trans hX.symm), ite_eq_left hX, ite_eq_left hX]
        · rw [ite_eq_right hX, ite_eq_right hX, mul_zero]
      simp_rw [hterm]
      exact sum_agreeOff_comp e (fun _ ↦ false) (fun z ↦ U (Y ∘ e) z * ψ.ofLp z)
    · rw [ite_eq_right hA]
      refine Finset.sum_eq_zero fun X _ ↦ ?_
      by_cases hX : AgreeOff e X (fun _ ↦ false)
      · have hne : ¬AgreeOff e Y X := fun hYX ↦ hA (hYX.trans hX)
        rw [ite_eq_right hne, zero_mul]
      · rw [ite_eq_right hX, mul_zero]
  | query slots =>
    rw [OracleLayer.wellFormed_query_iff] at hL
    rcases hL with ⟨_, _, hlt⟩
    ext Y
    rw [shiftOracleLayer, OracleLayer.eval_query, OracleLayer.eval_query,
      OracleLayer.slotsPhaseIsometry_apply, padBlock_apply, padBlock_apply,
      OracleLayer.slotsPhaseIsometry_apply]
    by_cases hA : AgreeOff e Y (fun _ ↦ false)
    · rw [ite_eq_left hA, ite_eq_left hA]
      congr 1
      rw [OracleLayer.slotsPhase_eq, OracleLayer.slotsPhase_eq, List.map_map]
      congr 1
      refine List.map_congr_left fun s hs ↦ ?_
      simp only [Function.comp_apply, OracleLayer.slotPhase_eq, shiftOracleSlot, List.map_map]
      have hrb : ∀ q < W, readBit Y (q + o) = readBit (Y ∘ e) q := fun q hq ↦ by
        rw [readBit_of_lt Y (by omega), readBit_of_lt (Y ∘ e) hq]
        rfl
      have hqs : s.1.map (readBit Y ∘ (· + o)) = s.1.map (readBit (Y ∘ e)) :=
        List.map_congr_left fun q hq ↦ hrb q (hlt s hs q (List.mem_cons_of_mem _ hq))
      have hph : readBit Y (s.2 + o) = readBit (Y ∘ e) s.2 :=
        hrb s.2 (hlt s hs s.2 (List.mem_cons_self ..))
      rw [hqs, hph]
    · rw [ite_eq_right hA, ite_eq_right hA, mul_zero]

lemma runLayers_map_shiftOracleLayer_padBlock {W m o totalW : ℕ} (hle : o + W ≤ totalW)
    (O : Oracle) {ls : List OracleLayer} (hls : ∀ L ∈ ls, L.WellFormed W m) (ψ : Qubits W) :
    LayeredOracleCircuit.runLayers totalW O (ls.map (shiftOracleLayer o))
        (padBlock (blockEmb o hle) ψ) =
      padBlock (blockEmb o hle) (LayeredOracleCircuit.runLayers W O ls ψ) := by
  induction ls generalizing ψ with
  | nil =>
    rw [List.map_nil, LayeredOracleCircuit.runLayers_nil, LayeredOracleCircuit.runLayers_nil]
  | cons L rest ih =>
    rw [List.map_cons, LayeredOracleCircuit.runLayers_cons, LayeredOracleCircuit.runLayers_cons,
      eval_shiftOracleLayer_padBlock hle O (hls L (List.mem_cons_self ..)) ψ]
    exact ih (fun L' hL' ↦ hls L' (List.mem_cons_of_mem _ hL')) _

/-! ### Part 2: Query Positions and Exact Pre-Query State Correspondence -/

/-- List of layer indices `idx` where `ls[idx]` is a `.query` layer, in increasing order. -/
@[expose] def queryPositions (ls : List OracleLayer) : List ℕ :=
  (List.range ls.length).filter fun idx ↦ (ls.getD idx (.gates [])).isQuery

lemma queryPositions_eq (ls : List OracleLayer) :
    queryPositions ls =
      (List.range ls.length).filter fun idx ↦ (ls.getD idx (.gates [])).isQuery := rfl

lemma queryPositions_cons (L : OracleLayer) (rest : List OracleLayer) :
    queryPositions (L :: rest) =
      if L.isQuery then 0 :: (queryPositions rest).map (· + 1)
      else (queryPositions rest).map (· + 1) := by
  unfold queryPositions
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.getD_cons_zero]
  have hmap : ((List.range rest.length).map Nat.succ).filter
        (fun idx ↦ ((L :: rest).getD idx (.gates [])).isQuery) =
      ((List.range rest.length).filter
        (fun idx ↦ (rest.getD idx (.gates [])).isQuery)).map (· + 1) := by
    rw [List.filter_map]
    simp only [Function.comp_def, Nat.succ_eq_add_one, List.getD_cons_succ]
  rw [hmap]

lemma length_queryPositions (ls : List OracleLayer) :
    (queryPositions ls).length = ls.countP OracleLayer.isQuery := by
  induction ls with
  | nil => rfl
  | cons L rest ih =>
    rw [queryPositions_cons, List.countP_cons]
    cases L.isQuery <;> simp [ih]

private lemma splitRounds_preQuery_spec (W : ℕ) (O : Oracle) (ls : List OracleLayer) :
    ∀ (r : ℕ) (hr : r < (queryPositions ls).length) (ψ : Qubits W),
      let idx := (queryPositions ls)[r]'hr
      idx < ls.length ∧
      (match ls.getD idx (.gates []) with
        | .query slots => slots
        | .gates _ => []) =
          ((LayeredOracleCircuit.splitRounds ls).1[r]'(by
            rw [LayeredOracleCircuit.length_splitRounds_fst, ← length_queryPositions]
            exact hr)).2 ∧
      LayeredOracleCircuit.runLayers W O (ls.take idx) ψ =
        LayeredOracleCircuit.runGateLists W
          ((LayeredOracleCircuit.splitRounds ls).1[r]'(by
            rw [LayeredOracleCircuit.length_splitRounds_fst, ← length_queryPositions]
            exact hr)).1
          (((LayeredOracleCircuit.splitRounds ls).1.take r).foldl
            (fun φ seg ↦ OracleLayer.slotsPhaseIsometry W O seg.2
              (LayeredOracleCircuit.runGateLists W seg.1 φ)) ψ) := by
  induction ls with
  | nil => intro r hr; simp [queryPositions] at hr
  | cons L rest ih =>
    intro r hr ψ
    cases L with
    | gates gs =>
      have hqp : queryPositions (.gates gs :: rest) = (queryPositions rest).map (· + 1) := by
        rw [queryPositions_cons]; simp
      have hr' : r < (queryPositions rest).length := by simpa [hqp] using hr
      have hidx :
          (queryPositions (.gates gs :: rest))[r]'hr = (queryPositions rest)[r]'hr' + 1 := by
        simp [hqp]
      have hrec := ih r hr' ((OracleLayer.gates gs).eval W O ψ)
      have hne : (LayeredOracleCircuit.splitRounds rest).1 ≠ [] := by
        intro hnil
        have hlen := LayeredOracleCircuit.length_splitRounds_fst rest
        rw [hnil, List.length_nil, ← length_queryPositions] at hlen
        omega
      obtain ⟨seg0, segs, hseg⟩ := List.exists_cons_of_ne_nil hne
      have hsp_eq : (LayeredOracleCircuit.splitRounds (.gates gs :: rest)).1 =
          (gs :: seg0.1, seg0.2) :: segs := by
        rw [LayeredOracleCircuit.splitRounds_cons_gates, hseg]
      have hgs_comp : ∀ (gss : List (List GateCode)) (φ : Qubits W),
          LayeredOracleCircuit.runGateLists W gss ((OracleLayer.gates gs).eval W O φ) =
            LayeredOracleCircuit.runGateLists W (gs :: gss) φ := fun gss φ ↦ by
        rw [LayeredOracleCircuit.runGateLists_eq, OracleLayer.eval_gates,
          LayeredOracleCircuit.runGateLists_eq, List.flatten_cons, Circuit.ofCodes_append,
          Circuit.eval_append]
      dsimp only
      refine ⟨by rw [hidx, List.length_cons]; exact Nat.succ_lt_succ hrec.1, ?_, ?_⟩
      · rw [hidx, List.getD_cons_succ, hrec.2.1]
        cases r with
        | zero => simp [hsp_eq, hseg]
        | succ r' => simp [hsp_eq, hseg]
      · rw [hidx, List.take_succ_cons, LayeredOracleCircuit.runLayers_cons, hrec.2.2]
        cases r with
        | zero =>
          simp only [List.take_zero, List.foldl_nil, hsp_eq, hseg, List.getElem_cons_zero]
          exact hgs_comp seg0.1 ψ
        | succ r' =>
          simp only [hsp_eq, hseg, List.getElem_cons_succ, List.take_succ_cons, List.foldl_cons,
            hgs_comp]
    | query slots =>
      have hqp :
          queryPositions (.query slots :: rest) = 0 :: (queryPositions rest).map (· + 1) := by
        rw [queryPositions_cons]; simp
      have hsp_eq : (LayeredOracleCircuit.splitRounds (.query slots :: rest)).1 =
          ([], slots) :: (LayeredOracleCircuit.splitRounds rest).1 := by
        rw [LayeredOracleCircuit.splitRounds_cons_query]
      cases r with
      | zero =>
        have hidx : (queryPositions (.query slots :: rest))[0]'hr = 0 := by simp [hqp]
        dsimp only
        rw [hidx]
        refine ⟨Nat.zero_lt_succ _, by simp [hsp_eq], ?_⟩
        simp only [List.take_zero, LayeredOracleCircuit.runLayers_nil, List.foldl_nil, hsp_eq,
          List.getElem_cons_zero]
        rw [LayeredOracleCircuit.runGateLists_eq]
        simp [Circuit.eval_nil]
      | succ r' =>
        have hr' : r' < (queryPositions rest).length := by simpa [hqp] using hr
        have hidx : (queryPositions (.query slots :: rest))[r' + 1]'hr =
            (queryPositions rest)[r']'hr' + 1 := by simp [hqp]
        have hrec := ih r' hr' (OracleLayer.slotsPhaseIsometry W O slots ψ)
        dsimp only
        refine ⟨by rw [hidx, List.length_cons]; exact Nat.succ_lt_succ hrec.1, ?_, ?_⟩
        · rw [hidx, List.getD_cons_succ, hrec.2.1]
          simp [hsp_eq]
        · rw [hidx, List.take_succ_cons, LayeredOracleCircuit.runLayers_cons,
            OracleLayer.eval_query]
          have hnil_g : LayeredOracleCircuit.runGateLists W [] ψ = ψ := by
            rw [LayeredOracleCircuit.runGateLists_eq]
            simp [Circuit.eval_nil]
          simp only [hsp_eq, List.getElem_cons_succ, List.take_succ_cons, List.foldl_cons, hnil_g]
          exact hrec.2.2

/-! ### Part 3: Construction of `prefixIntervalCircuit` -/

/-- Build the prefix interval-weight circuit once the `r`-th query layer index `idx` and the `j`-th
slot `s` are found. -/
@[expose] def prefixIntervalCircuitCore (C : LayeredOracleCircuit) (x : List Bool)
    (idx : ℕ) (s : OracleSlot) (aBits bBits : List Bool) : LayeredOracleCircuit :=
  let m := C.queryWidth
  let W := C.width
  let L := Nat.clog 2 (m + 1)
  let cap := 2 * (m + 1) + 2
  let stride := cappedPow2 cap L
  let cmpSize := 2 * (L + 1) * stride
  let ancA := 1 + W
  let ancB := ancA + cmpSize
  let gtA := ancB + cmpSize
  let leB := gtA + 1
  let totalW := leB + 1
  let qs' := s.1.map (· + 1)
  let initL : List GateCode :=
    ((List.range W).filter fun i ↦ x.getD i false).map fun i ↦ (false, 1 + i, [])
  let preL : List OracleLayer := (C.layers.take idx).map (shiftOracleLayer 1)
  let cmpA := ltTreeLayers cap qs' aBits ancA L
  let cmpB := ltTreeLayers cap qs' bBits ancB L
  let comb : List (List GateCode) :=
    [ [(false, gtA, [ltEqWire ancA stride L 0])],
      [(false, gtA, [ltLtWire ancA stride L 0])],
      [(false, gtA, [])],
      [(false, leB, [ltEqWire ancB stride L 0])],
      [(false, leB, [ltLtWire ancB stride L 0])],
      [(false, 0, [gtA, leB])] ]
  { width := totalW
    queryWidth := m
    layers := [OracleLayer.gates initL] ++ preL ++ (cmpA ++ cmpB ++ comb).map OracleLayer.gates }

lemma prefixIntervalCircuitCore_eq (C : LayeredOracleCircuit) (x : List Bool)
    (idx : ℕ) (s : OracleSlot) (aBits bBits : List Bool) :
    prefixIntervalCircuitCore C x idx s aBits bBits =
      let m := C.queryWidth; let W := C.width; let L := Nat.clog 2 (m + 1)
      let cap := 2 * (m + 1) + 2; let stride := cappedPow2 cap L
      let cmpSize := 2 * (L + 1) * stride
      let ancA := 1 + W; let ancB := ancA + cmpSize
      let gtA := ancB + cmpSize; let leB := gtA + 1; let totalW := leB + 1
      let qs' := s.1.map (· + 1)
      let initL : List GateCode :=
        ((List.range W).filter fun i ↦ x.getD i false).map fun i ↦ (false, 1 + i, [])
      let preL : List OracleLayer := (C.layers.take idx).map (shiftOracleLayer 1)
      let cmpA := ltTreeLayers cap qs' aBits ancA L
      let cmpB := ltTreeLayers cap qs' bBits ancB L
      let comb : List (List GateCode) :=
        [ [(false, gtA, [ltEqWire ancA stride L 0])],
          [(false, gtA, [ltLtWire ancA stride L 0])],
          [(false, gtA, [])],
          [(false, leB, [ltEqWire ancB stride L 0])],
          [(false, leB, [ltLtWire ancB stride L 0])],
          [(false, 0, [gtA, leB])] ]
      { width := totalW, queryWidth := m,
        layers := [OracleLayer.gates initL] ++ preL ++
          (cmpA ++ cmpB ++ comb).map OracleLayer.gates } := rfl

/-- Extract the parallel query slot list from an `OracleLayer` (or `[]` for gate layers). -/
@[expose] def layerSlots : OracleLayer → List OracleSlot
  | .query sl => sl
  | .gates _ => []

lemma layerSlots_query (sl : List OracleSlot) : layerSlots (.query sl) = sl := rfl

lemma layerSlots_gates (gs : List GateCode) : layerSlots (.gates gs) = [] := rfl

lemma layerSlots_eq (L : OracleLayer) :
    layerSlots L = match L with | .query sl => sl | .gates _ => [] := by
  cases L <;> rfl

/-- Prefix interval-weight oracle circuit for round `r`, parallel slot `j`, and binary interval
endpoints `aBits`, `bBits` (testing `a ≤ i < b` on `Fin (2 ^ (C.queryWidth + 1) - 1)`). -/
@[expose] def prefixIntervalCircuit (C : LayeredOracleCircuit) (x : List Bool)
    (r j : ℕ) (aBits bBits : List Bool) : LayeredOracleCircuit :=
  let qpos := queryPositions C.layers
  (qpos[r]?).elim
    { width := 1, queryWidth := 0, layers := [] }
    fun idx ↦
      ((layerSlots (C.layers.getD idx (.gates [])))[j]?).elim
        { width := 1, queryWidth := 0, layers := [] }
        fun s ↦ prefixIntervalCircuitCore C x idx s aBits bBits

lemma prefixIntervalCircuit_eq (C : LayeredOracleCircuit) (x : List Bool)
    (r j : ℕ) (aBits bBits : List Bool) :
    prefixIntervalCircuit C x r j aBits bBits =
      let qpos := queryPositions C.layers
      (qpos[r]?).elim { width := 1, queryWidth := 0, layers := [] } fun idx ↦
        ((layerSlots (C.layers.getD idx (.gates [])))[j]?).elim
          { width := 1, queryWidth := 0, layers := [] }
          fun s ↦ prefixIntervalCircuitCore C x idx s aBits bBits := rfl

private lemma two_pow_clog_le_cap (m : ℕ) :
    2 ^ Nat.clog 2 (m + 1) ≤ 2 * (m + 1) + 2 := by
  by_cases h : m = 0
  · subst h; decide
  · have hpos : 0 < Nat.clog 2 (m + 1) := Nat.clog_pos (by norm_num) (by omega)
    have hlt : 2 ^ (Nat.clog 2 (m + 1) - 1) < m + 1 :=
      Nat.pow_pred_clog_lt_self (b := 2) (x := m + 1) (by omega)
    have hpow : 2 ^ Nat.clog 2 (m + 1) = 2 * 2 ^ (Nat.clog 2 (m + 1) - 1) := by
      conv_lhs => rw [show Nat.clog 2 (m + 1) = (Nat.clog 2 (m + 1) - 1) + 1 by omega, pow_succ]
      ring
    omega

private lemma prefixIntervalCircuit_cases (C : LayeredOracleCircuit) (x : List Bool)
    (r j : ℕ) (aBits bBits : List Bool) (P : LayeredOracleCircuit → Prop)
    (hnone : P { width := 1, queryWidth := 0, layers := [] })
    (hsome : ∀ idx s, (queryPositions C.layers)[r]? = some idx →
      (layerSlots (C.layers.getD idx (.gates [])))[j]? = some s →
      P (prefixIntervalCircuitCore C x idx s aBits bBits)) :
    P (prefixIntervalCircuit C x r j aBits bBits) := by
  unfold prefixIntervalCircuit
  dsimp only
  cases hpos : (queryPositions C.layers)[r]? with
  | none => simpa using hnone
  | some idx =>
    rw [Option.elim_some]
    cases hsl : (layerSlots (C.layers.getD idx (.gates [])))[j]? with
    | none => simpa using hnone
    | some s => rw [Option.elim_some]; exact hsome idx s hpos hsl

lemma depth_prefixIntervalCircuit_le (C : LayeredOracleCircuit) (x : List Bool)
    (r j : ℕ) (aBits bBits : List Bool) :
    (prefixIntervalCircuit C x r j aBits bBits).depth ≤
      C.depth + 6 * Nat.clog 2 (C.queryWidth + 1) + 15 := by
  refine prefixIntervalCircuit_cases C x r j aBits bBits
    (fun D ↦ D.depth ≤ C.depth + 6 * Nat.clog 2 (C.queryWidth + 1) + 15) ?_ ?_
  · rw [LayeredOracleCircuit.depth_eq]; simp
  · intro idx s _ _
    rw [LayeredOracleCircuit.depth_eq, LayeredOracleCircuit.depth_eq]
    simp only [prefixIntervalCircuitCore, List.length_append, List.length_cons,
      List.length_nil, List.length_map, List.length_take, length_ltTreeLayers]
    omega

lemma queryRounds_prefixIntervalCircuit_le (C : LayeredOracleCircuit) (x : List Bool)
    (r j : ℕ) (aBits bBits : List Bool) :
    (prefixIntervalCircuit C x r j aBits bBits).queryRounds ≤ C.queryRounds := by
  refine prefixIntervalCircuit_cases C x r j aBits bBits
    (fun D ↦ D.queryRounds ≤ C.queryRounds) ?_ ?_
  · rw [LayeredOracleCircuit.queryRounds_eq]; simp
  · intro idx s _ _
    rw [LayeredOracleCircuit.queryRounds_eq, LayeredOracleCircuit.queryRounds_eq]
    simp only [prefixIntervalCircuitCore, List.countP_append,
      List.countP_cons, List.countP_nil, OracleLayer.isQuery_gates,
      Bool.false_eq_true, ↓reduceIte]
    have hmap0 : ∀ gs : List (List GateCode),
        (gs.map OracleLayer.gates).countP OracleLayer.isQuery = 0 := fun gs ↦ by
      rw [List.countP_eq_zero]
      intro L hL; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hL; simp
    have hsh : ((C.layers.take idx).map (shiftOracleLayer 1)).countP OracleLayer.isQuery =
        (C.layers.take idx).countP OracleLayer.isQuery := by
      rw [List.countP_map]
      refine List.countP_congr fun L _ ↦ ?_
      cases L <;> simp [shiftOracleLayer]
    have htake : (C.layers.take idx).countP OracleLayer.isQuery ≤
        C.layers.countP OracleLayer.isQuery := by
      have hsp := (List.take_append_drop idx C.layers).symm
      conv_rhs => rw [hsp, List.countP_append]
      omega
    rw [hmap0, hsh]; omega

lemma queryWidth_prefixIntervalCircuit_le (C : LayeredOracleCircuit) (x : List Bool)
    (r j : ℕ) (aBits bBits : List Bool) :
    (prefixIntervalCircuit C x r j aBits bBits).queryWidth ≤ C.queryWidth := by
  unfold prefixIntervalCircuit
  dsimp only
  cases hpos : (queryPositions C.layers)[r]? with
  | none => rw [Option.elim_none]; simp
  | some idx =>
    rw [Option.elim_some]
    cases hsl : (layerSlots (C.layers.getD idx (.gates [])))[j]? with
    | none => rw [Option.elim_none]; simp
    | some s => rw [Option.elim_some]; simp [prefixIntervalCircuitCore]

private lemma foldl_max_gates_map {f : ℕ → OracleLayer → ℕ}
    (hf_g : ∀ a gs, f a (.gates gs) = a) (gs : List (List GateCode)) (acc : ℕ) :
    (gs.map OracleLayer.gates).foldl f acc = acc := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g rest ih => simp [hf_g, ih]

private lemma foldl_max_shift {f : ℕ → OracleLayer → ℕ}
    (hf_g : ∀ a gs, f a (.gates gs) = a) (hf_q : ∀ a s, f a (.query s) = max a s.length)
    (ls : List OracleLayer) (o acc : ℕ) :
    (ls.map (shiftOracleLayer o)).foldl f acc = ls.foldl f acc := by
  induction ls generalizing acc with
  | nil => rfl
  | cons L rest ih =>
    cases L with
    | gates gs => simp only [List.map_cons, shiftOracleLayer, List.foldl_cons, hf_g]; exact ih acc
    | query slots =>
      simp only [List.map_cons, shiftOracleLayer, List.foldl_cons, hf_q, List.length_map]
      exact ih _

private lemma foldl_max_le_append_right {f : ℕ → OracleLayer → ℕ}
    (hf_g : ∀ a gs, f a (.gates gs) = a) (hf_q : ∀ a s, f a (.query s) = max a s.length)
    (ls₁ ls₂ : List OracleLayer) (acc : ℕ) :
    ls₁.foldl f acc ≤ (ls₁ ++ ls₂).foldl f acc := by
  rw [List.foldl_append]
  set b := ls₁.foldl f acc
  clear_value b
  induction ls₂ generalizing b with
  | nil => exact le_rfl
  | cons L rest ih =>
    cases L with
    | gates gs => simp only [List.foldl_cons, hf_g]; exact ih b
    | query slots =>
      simp only [List.foldl_cons, hf_q]
      exact le_trans (le_max_left _ _) (ih (max b slots.length))

lemma maxParallelSlots_prefixIntervalCircuit_le (C : LayeredOracleCircuit) (x : List Bool)
    (r j : ℕ) (aBits bBits : List Bool) :
    (prefixIntervalCircuit C x r j aBits bBits).maxParallelSlots ≤ C.maxParallelSlots := by
  refine prefixIntervalCircuit_cases C x r j aBits bBits
    (fun D ↦ D.maxParallelSlots ≤ C.maxParallelSlots) ?_ ?_
  · rw [LayeredOracleCircuit.maxParallelSlots_eq]; simp
  · intro idx s _ _
    rw [LayeredOracleCircuit.maxParallelSlots_eq, LayeredOracleCircuit.maxParallelSlots_eq]
    dsimp only [prefixIntervalCircuitCore]
    rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_max_gates_map (fun _ _ ↦ rfl),
      foldl_max_shift (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
    have hsp := (List.take_append_drop idx C.layers).symm
    conv_rhs => rw [hsp]
    exact foldl_max_le_append_right (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _ _ 0

lemma wellFormed_prefixIntervalCircuit {C : LayeredOracleCircuit} {x : List Bool}
    (hC : C.WellFormed x.length) (r j : ℕ) (aBits bBits : List Bool) :
    (prefixIntervalCircuit C x r j aBits bBits).WellFormed 0 := by
  have hC' := (LayeredOracleCircuit.wellFormed_iff _ _).mp hC
  unfold prefixIntervalCircuit
  dsimp only
  cases hpos : (queryPositions C.layers)[r]? with
  | none =>
    rw [Option.elim_none, LayeredOracleCircuit.wellFormed_iff]
    exact ⟨Nat.zero_le _, Nat.zero_lt_one, by simp⟩
  | some idx =>
    rw [Option.elim_some]
    have hidx_mem : idx ∈ queryPositions C.layers := List.mem_of_getElem? hpos
    have hidx_lt : idx < C.layers.length := List.mem_range.mp (List.mem_filter.mp hidx_mem).1
    cases hsl : (layerSlots (C.layers.getD idx (.gates [])))[j]? with
    | none =>
      rw [Option.elim_none, LayeredOracleCircuit.wellFormed_iff]
      exact ⟨Nat.zero_le _, Nat.zero_lt_one, by simp⟩
    | some s =>
      rw [Option.elim_some]
      simp only [prefixIntervalCircuitCore, LayeredOracleCircuit.wellFormed_iff]
      set m := C.queryWidth
      set W := C.width
      set L := Nat.clog 2 (m + 1)
      set cap := 2 * (m + 1) + 2
      set stride := cappedPow2 cap L
      set cmpSize := 2 * (L + 1) * stride
      set ancA := 1 + W
      set ancB := ancA + cmpSize
      set gtA := ancB + cmpSize
      set leB := gtA + 1
      set totalW := leB + 1
      have hcap : 2 ^ L ≤ cap := two_pow_clog_le_cap m
      have hstr : stride = 2 ^ L := by dsimp only [stride]; rw [cappedPow2_eq, min_eq_right hcap]
      have h1L : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
      have hmlt : m + 1 ≤ 2 ^ L := Nat.le_pow_clog one_lt_two (m + 1)
      have hlayer_wf : (C.layers.getD idx (.gates [])).WellFormed W m := by
        rw [List.getD_eq_getElem _ _ hidx_lt]
        exact hC'.2.2 _ (List.getElem_mem hidx_lt)
      have hs_wf : s.1.length = m + 1 ∧ s.1.Nodup ∧ ∀ q ∈ s.1, q < W := by
        cases hL : C.layers.getD idx (.gates []) with
        | gates _ => rw [hL] at hsl; simp [layerSlots] at hsl
        | query slots =>
          rw [hL] at hsl hlayer_wf
          rw [OracleLayer.wellFormed_query_iff] at hlayer_wf
          have hsmem : s ∈ slots := List.mem_of_getElem? (by simpa [layerSlots] using hsl)
          refine ⟨hlayer_wf.1 s hsmem, ?_, fun q hq ↦ hlayer_wf.2.2 s hsmem q
            (List.mem_cons_of_mem _ hq)⟩
          have hnd_s : (s.2 :: s.1).Nodup := (List.nodup_flatMap.mp hlayer_wf.2.1).1 s hsmem
          exact (List.nodup_cons.mp hnd_s).2
      have hqs'_nd : (s.1.map (· + 1)).Nodup := hs_wf.2.1.map fun a b h ↦ by omega
      have hqs'_lt : ∀ q ∈ s.1.map (· + 1), q < totalW := fun q hq ↦ by
        obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        have := hs_wf.2.2 q₀ hq₀; omega
      have hqs'_len : (s.1.map (· + 1)).length ≤ 2 ^ L := by
        rw [List.length_map, hs_wf.1]; exact hmlt
      have hdisjA : ∀ q ∈ s.1.map (· + 1), q < ancA ∨ ancA + 2 * (L + 1) * 2 ^ L ≤ q := by
        intro q hq; obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        exact Or.inl (by have := hs_wf.2.2 q₀ hq₀; omega)
      have hdisjB : ∀ q ∈ s.1.map (· + 1), q < ancB ∨ ancB + 2 * (L + 1) * 2 ^ L ≤ q := by
        intro q hq; obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        exact Or.inl (by have := hs_wf.2.2 q₀ hq₀; omega)
      have hcmpA := (isClassical_ltTreeLayers (m := totalW) aBits hcap hqs'_len hqs'_nd hqs'_lt
        (by rw [← hstr]; omega) hdisjA).1
      have hcmpB := (isClassical_ltTreeLayers (m := totalW) bBits hcap hqs'_len hqs'_nd hqs'_lt
        (by rw [← hstr]; omega) hdisjB).1
      refine ⟨Nat.zero_le _, by omega, fun layer hlayer ↦ ?_⟩
      simp only [List.mem_append, List.mem_singleton, List.mem_map] at hlayer
      rcases hlayer with (rfl | ⟨L₀, hL₀, rfl⟩) | ⟨gs, hgs, rfl⟩
      · rw [OracleLayer.wellFormed_gates_iff]
        exact wellFormedGateLayer_not_list (List.nodup_range.filter _)
          (fun i hi ↦ by have := List.mem_range.mp (List.mem_filter.mp hi).1; omega)
          (fun _ _ _ _ h ↦ by omega)
      · exact wellFormed_shiftOracleLayer (by omega) (hC'.2.2 L₀ (List.mem_of_mem_take hL₀))
      · rw [OracleLayer.wellFormed_gates_iff]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hgs
        rcases hgs with (h | h) | (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact hcmpA gs h
        · exact hcmpB gs h
        · have hltA : ltEqWire ancA stride L 0 < ancB := by
            simp only [ltEqWire_eq, ancB, cmpSize]; nlinarith
          rw [wellFormedGateLayer_iff]
          refine ⟨fun g hg ↦ ?_, by simp [gateCodeWires_eq]; omega⟩
          rw [List.mem_singleton.mp hg]
          refine ⟨by simp, by simp; omega, fun w hw ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> omega
        · have hltA : ltLtWire ancA stride L 0 < ancB := by
            simp only [ltLtWire_eq, ancB, cmpSize]; nlinarith
          rw [wellFormedGateLayer_iff]
          refine ⟨fun g hg ↦ ?_, by simp [gateCodeWires_eq]; omega⟩
          rw [List.mem_singleton.mp hg]
          refine ⟨by simp, by simp; omega, fun w hw ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> omega
        · rw [wellFormedGateLayer_iff]
          refine ⟨fun g hg ↦ ?_, by simp [gateCodeWires_eq]⟩
          rw [List.mem_singleton.mp hg]
          exact ⟨by simp, by simp, fun w hw ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; omega⟩
        · have hltB : ltEqWire ancB stride L 0 < gtA := by
            simp only [ltEqWire_eq, gtA, cmpSize]; nlinarith
          rw [wellFormedGateLayer_iff]
          refine ⟨fun g hg ↦ ?_, by simp [gateCodeWires_eq]; omega⟩
          rw [List.mem_singleton.mp hg]
          refine ⟨by simp, by simp; omega, fun w hw ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> omega
        · have hltB : ltLtWire ancB stride L 0 < gtA := by
            simp only [ltLtWire_eq, gtA, cmpSize]; nlinarith
          rw [wellFormedGateLayer_iff]
          refine ⟨fun g hg ↦ ?_, by simp [gateCodeWires_eq]; omega⟩
          rw [List.mem_singleton.mp hg]
          refine ⟨by simp, by simp; omega, fun w hw ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> omega
        · rw [wellFormedGateLayer_iff]
          refine ⟨fun g hg ↦ ?_, by simp [gateCodeWires_eq]; omega⟩
          rw [List.mem_singleton.mp hg]
          refine ⟨by simp, by simp; omega, fun w hw ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> omega

/-! ### Part 4: Exact Acceptance Probability of `prefixIntervalCircuit` -/

private lemma runLayers_gates_map (W : ℕ) (O : Oracle) (ls : List (List GateCode))
    (ψ : Qubits W) :
    LayeredOracleCircuit.runLayers W O (ls.map OracleLayer.gates) ψ =
      Circuit.eval (Circuit.ofCodes W ls.flatten) ψ := by
  induction ls generalizing ψ with
  | nil =>
    rw [List.map_nil, LayeredOracleCircuit.runLayers_nil, List.flatten_nil]
    simp [Circuit.eval_nil]
  | cons gs rest ih =>
    rw [List.map_cons, LayeredOracleCircuit.runLayers_cons, OracleLayer.eval_gates, ih,
      List.flatten_cons, Circuit.ofCodes_append, Circuit.eval_append]

/-- Exact acceptance probability of `prefixIntervalCircuit C x r j aBits bBits`: equals the sum of
single-slot query weights over `i ∈ [a, b)` at round `r` and parallel slot `j`. -/
theorem acceptProb_prefixIntervalCircuit {C : LayeredOracleCircuit} {x : List Bool}
    (hC : C.WellFormed x.length) (O : Oracle) (r : Fin C.effectiveRounds)
    (j : Fin C.effectiveSlots) (aBits bBits : List Bool) :
    let a := lsbValue ((List.range (C.queryWidth + 1)).map fun k ↦ aBits.getD k false)
    let b := lsbValue ((List.range (C.queryWidth + 1)).map fun k ↦ bBits.getD k false)
    (prefixIntervalCircuit C x r.val j.val aBits bBits).acceptProb O [] =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (C.queryWidth + 1) - 1) ↦ a ≤ i.val ∧ i.val < b),
        (C.toParallelQuantumAlg x).slotRoundIndexWeight r j (oracleFinVec C.queryWidth O) i := by
  have hC' := (LayeredOracleCircuit.wellFormed_iff _ _).mp hC
  dsimp only
  set a := lsbValue ((List.range (C.queryWidth + 1)).map fun k ↦ aBits.getD k false)
  set b := lsbValue ((List.range (C.queryWidth + 1)).map fun k ↦ bBits.getD k false)
  have htriv_zero :
      ({ width := 1, queryWidth := 0, layers := [] } : LayeredOracleCircuit).acceptProb
        O [] = 0 := by
    rw [LayeredOracleCircuit.acceptProb_eq, LayeredOracleCircuit.runLayers_nil]
    unfold measureProb
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    rw [mem_accepting Nat.zero_lt_one] at hy
    have hne : y ≠ inputState 1 [] := fun h ↦ by
      have h0 := congrFun h ⟨0, Nat.zero_lt_one⟩
      rw [hy] at h0; simp [inputState] at h0
    simp [ket_apply, hne]
  have hweight_zero_of_none :
      (C.paddedSegments[r.val]'(C.length_paddedSegments.symm ▸ r.isLt)).2[j.val]? = none →
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (C.queryWidth + 1) - 1) ↦ a ≤ i.val ∧ i.val < b),
        (C.toParallelQuantumAlg x).slotRoundIndexWeight r j (oracleFinVec C.queryWidth O) i =
        0 := by
    intro hnone
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [C.slotRoundIndexWeight_eq_preQueryState hC O x r j i]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [LayeredOracleCircuit.slotQueryTuple_apply, hnone]
    simp
  unfold prefixIntervalCircuit
  dsimp only
  cases hpos : (queryPositions C.layers)[r.val]? with
  | none =>
    rw [Option.elim_none, htriv_zero]
    symm
    refine hweight_zero_of_none ?_
    have hr_ge : (queryPositions C.layers).length ≤ r.val := List.getElem?_eq_none_iff.mp hpos
    rw [length_queryPositions] at hr_ge
    have hrlt : r.val < max 1 (C.layers.countP OracleLayer.isQuery) := by
      simpa only [LayeredOracleCircuit.effectiveRounds_eq,
        LayeredOracleCircuit.queryRounds_eq] using r.isLt
    have hr_eq : C.layers.countP OracleLayer.isQuery = 0 := by omega
    have hemp : (LayeredOracleCircuit.splitRounds C.layers).1.isEmpty = true := by
      rw [List.isEmpty_iff, ← List.length_eq_zero_iff, LayeredOracleCircuit.length_splitRounds_fst]
      exact hr_eq
    have hr0 : r.val = 0 := by omega
    simp [LayeredOracleCircuit.paddedSegments_eq, hemp, hr0]
  | some idx =>
    rw [Option.elim_some]
    have hr_lt : r.val < (queryPositions C.layers).length := by
      by_contra hge
      rw [List.getElem?_eq_none (not_lt.mp hge)] at hpos
      simp at hpos
    have hidx_eq : idx = (queryPositions C.layers)[r.val]'hr_lt := by
      rw [List.getElem?_eq_getElem hr_lt] at hpos
      exact Option.some.inj hpos.symm
    have hspec := splitRounds_preQuery_spec C.width O C.layers r.val hr_lt
      (ket (inputState C.width x))
    have hne_sp : (LayeredOracleCircuit.splitRounds C.layers).1.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff_exists_mem]
      have hlen : 0 < (LayeredOracleCircuit.splitRounds C.layers).1.length := by
        rw [LayeredOracleCircuit.length_splitRounds_fst, ← length_queryPositions]; omega
      exact ⟨_, List.getElem_mem hlen⟩
    have hpad_eq : C.paddedSegments = (LayeredOracleCircuit.splitRounds C.layers).1 := by
      rw [LayeredOracleCircuit.paddedSegments_eq, hne_sp]; rfl
    have hslots_eq :
        layerSlots (C.layers.getD idx (.gates [])) =
          (C.paddedSegments[r.val]'(C.length_paddedSegments.symm ▸ r.isLt)).2 := by
      have h1 := hspec.2.1
      rw [← hidx_eq] at h1
      have h2 : layerSlots (C.layers.getD idx (.gates [])) =
          match C.layers.getD idx (.gates []) with | .query sl => sl | .gates _ => [] := by
        cases C.layers.getD idx (.gates []) <;> rfl
      rw [h2, h1]
      simp only [hpad_eq]
    cases hsl : (layerSlots (C.layers.getD idx (.gates [])))[j.val]? with
    | none =>
      rw [Option.elim_none, htriv_zero]
      exact (hweight_zero_of_none (by rwa [← hslots_eq])).symm
    | some s =>
      rw [Option.elim_some]
      have hs_get : (C.paddedSegments[r.val]'(C.length_paddedSegments.symm ▸ r.isLt)).2[j.val]? =
          some s := by rwa [← hslots_eq]
      have hidx_lt : idx < C.layers.length := hidx_eq ▸ hspec.1
      have hlayer_wf : (C.layers.getD idx (.gates [])).WellFormed C.width C.queryWidth := by
        rw [List.getD_eq_getElem _ _ hidx_lt]
        exact hC'.2.2 _ (List.getElem_mem hidx_lt)
      have hs_wf : s.1.length = C.queryWidth + 1 ∧ s.1.Nodup ∧ ∀ q ∈ s.1, q < C.width := by
        cases hL : C.layers.getD idx (.gates []) with
        | gates _ => rw [hL] at hsl; simp [layerSlots] at hsl
        | query slots =>
          rw [hL] at hsl hlayer_wf
          rw [OracleLayer.wellFormed_query_iff] at hlayer_wf
          have hsmem : s ∈ slots := List.mem_of_getElem? (by simpa [layerSlots] using hsl)
          refine ⟨hlayer_wf.1 s hsmem, ?_, fun q hq ↦ hlayer_wf.2.2 s hsmem q
            (List.mem_cons_of_mem _ hq)⟩
          exact (List.nodup_cons.mp ((List.nodup_flatMap.mp hlayer_wf.2.1).1 s hsmem)).2
      let m := C.queryWidth
      let W := C.width
      let L := Nat.clog 2 (m + 1)
      let cap := 2 * (m + 1) + 2
      let stride := cappedPow2 cap L
      let cmpSize := 2 * (L + 1) * stride
      let ancA := 1 + W
      let ancB := ancA + cmpSize
      let gtA := ancB + cmpSize
      let leB := gtA + 1
      let totalW := leB + 1
      have hcap : 2 ^ L ≤ cap := two_pow_clog_le_cap m
      have hstr : stride = 2 ^ L := by dsimp only [stride]; rw [cappedPow2_eq, min_eq_right hcap]
      have h1L : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
      have hmlt : m + 1 ≤ 2 ^ L := Nat.le_pow_clog one_lt_two (m + 1)
      let qs' := s.1.map (· + 1)
      let initL : List GateCode :=
        ((List.range W).filter fun i ↦ x.getD i false).map fun i ↦ (false, 1 + i, [])
      let preL : List OracleLayer := (C.layers.take idx).map (shiftOracleLayer 1)
      let cmpA := ltTreeLayers cap qs' aBits ancA L
      let cmpB := ltTreeLayers cap qs' bBits ancB L
      let comb : List (List GateCode) :=
        [ [(false, gtA, [ltEqWire ancA stride L 0])],
          [(false, gtA, [ltLtWire ancA stride L 0])],
          [(false, gtA, [])],
          [(false, leB, [ltEqWire ancB stride L 0])],
          [(false, leB, [ltLtWire ancB stride L 0])],
          [(false, 0, [gtA, leB])] ]
      let e : Fin W ↪ Fin totalW := blockEmb 1 (by omega)
      -- Classicality of init and post comparator stages
      have hwf_all := (LayeredOracleCircuit.wellFormed_iff _ _).mp
        (wellFormed_prefixIntervalCircuit hC r.val j.val aBits bBits)
      unfold prefixIntervalCircuit at hwf_all
      dsimp only at hwf_all
      rw [hpos, Option.elim_some, hsl, Option.elim_some] at hwf_all
      have hcl_init : GateCode.IsClassical totalW initL := by
        intro g hg
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        have hi' := List.mem_range.mp (List.mem_filter.mp hi).1
        exact ⟨rfl, by simp, by simp, fun q hq ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; omega⟩
      have hcl_post : GateCode.IsClassical totalW (cmpA ++ cmpB ++ comb).flatten := by
        refine isClassical_flatten_of_layers (fun layer hl ↦ ?_) (fun layer hl g hg ↦ ?_)
        · exact (OracleLayer.wellFormed_gates_iff _ _ _).mp (hwf_all.2.2 (.gates layer) (by
            dsimp only [prefixIntervalCircuitCore]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨layer, hl, rfl⟩)))
        · simp only [List.mem_append] at hl
          rcases hl with (h | h) | h
          · exact (isClassical_ltTreeLayers (m := totalW) aBits hcap
              (by rw [List.length_map, hs_wf.1]; exact hmlt) (hs_wf.2.1.map fun _ _ h ↦ by omega)
              (fun q hq ↦ by
                obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq; have := hs_wf.2.2 q₀ hq₀; omega)
              (by rw [← hstr]; omega)
              (fun q hq ↦ Or.inl (by
                obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq; have := hs_wf.2.2 q₀ hq₀; omega))).2
              layer h g hg
          · exact (isClassical_ltTreeLayers (m := totalW) bBits hcap
              (by rw [List.length_map, hs_wf.1]; exact hmlt) (hs_wf.2.1.map fun _ _ h ↦ by omega)
              (fun q hq ↦ by
                obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq; have := hs_wf.2.2 q₀ hq₀; omega)
              (by rw [← hstr]; omega)
              (fun q hq ↦ Or.inl (by
                obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq; have := hs_wf.2.2 q₀ hq₀; omega))).2
              layer h g hg
          · simp only [comb, List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
              (rw [List.mem_singleton.mp hg])
      -- Step 1: initL prepares `padBlock e (ket (inputState W x))`
      have hinit_state : Circuit.eval (Circuit.ofCodes totalW initL)
          (ket (inputState totalW [])) = padBlock e (ket (inputState W x)) := by
        rw [Circuit.eval_ofCodes_ket hcl_init]
        have hX : GateCode.classicalRun initL (inputState totalW []) =
            glue e (inputState W x) (fun _ ↦ false) := by
          refine funext_readBit fun q ↦ ?_
          rw [readBit_classicalRun_not_list (List.nodup_range.filter _)
            (fun i hi ↦ by have := List.mem_range.mp (List.mem_filter.mp hi).1; omega)
            (fun _ _ _ _ h ↦ by omega), readBit_inputState_of_le (Nat.zero_le _)]
          by_cases hq : 1 ≤ q ∧ q < 1 + W
          · have hex : (∃ i ∈ (List.range W).filter (fun i ↦ x.getD i false), 1 + i = q) ↔
                x.getD (q - 1) false = true := by
              constructor
              · rintro ⟨i, hi, heq⟩
                have := (List.mem_filter.mp hi).2
                have : i = q - 1 := by omega
                subst this; exact this
              · intro hx
                exact ⟨q - 1, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hx⟩, by omega⟩
            rw [if_congr hex rfl rfl]
            have hqlt : q < totalW := by omega
            rw [readBit_of_lt _ hqlt]
            have hge : glue e (inputState W x) (fun _ ↦ false) ⟨q, hqlt⟩ =
                x.getD (q - 1) false := by
              have hfeq : e ⟨q - 1, by omega⟩ = ⟨q, hqlt⟩ := by
                ext; change (q - 1) + 1 = q; omega
              rw [← hfeq, glue_apply_emb]; rfl
            rw [hge]
            cases x.getD (q - 1) false <;> decide
          · have hnot : ¬∃ i ∈ (List.range W).filter (fun i ↦ x.getD i false), 1 + i = q := by
              rintro ⟨i, hi, heq⟩
              have := List.mem_range.mp (List.mem_filter.mp hi).1; omega
            rw [ite_eq_right hnot]
            by_cases hqlt : q < totalW
            · rw [readBit_of_lt _ hqlt, glue_of_not]
              intro i hi
              have hv : i.val + 1 = q := congrArg Fin.val hi
              omega
            · rw [readBit_of_le _ (not_lt.mp hqlt)]
        rw [hX]
        ext Y
        rw [ket_apply, padBlock_apply]
        by_cases hA : AgreeOff e Y (fun _ ↦ false)
        · rw [ite_eq_left hA, ket_apply]
          refine if_congr ⟨fun h ↦ by rw [h, glue_comp], fun h ↦ ?_⟩ rfl rfl
          rw [← h, glue_comp_of_agreeOff hA]
        · rw [ite_eq_right hA, ite_eq_right]
          rintro rfl
          exact hA (agreeOff_glue e _ _)
      -- Step 2: preL produces `padBlock e (C.preQueryState O x r.val)`
      have hpre_state : LayeredOracleCircuit.runLayers totalW O preL
          (padBlock e (ket (inputState W x))) = padBlock e (C.preQueryState O x r.val) := by
        rw [runLayers_map_shiftOracleLayer_padBlock (by omega) O
          (fun L₀ hL₀ ↦ hC'.2.2 L₀ (List.mem_of_mem_take hL₀))]
        congr 1
        rw [hidx_eq, hspec.2.2, LayeredOracleCircuit.preQueryState_eq]
        dsimp only
        have hr_pad : r.val < C.paddedSegments.length := C.length_paddedSegments.symm ▸ r.isLt
        rw [List.getElem?_eq_getElem hr_pad]
        simp only [hpad_eq]
      -- Step 3: classical comparator + combine writes `decide (a < u ∧ u ≤ b)` into wire `0`
      have hpost_bit : ∀ Y : Fin totalW → Bool, AgreeOff e Y (fun _ ↦ false) →
          readBit (GateCode.classicalRun (cmpA ++ cmpB ++ comb).flatten Y) 0 =
            decide (a < lsbValue (s.1.map (readBit (Y ∘ e))) ∧
              lsbValue (s.1.map (readBit (Y ∘ e))) ≤ b) := by
        intro Y hA
        have hY_off : ∀ q, q = 0 ∨ 1 + W ≤ q → readBit Y q = false := fun q hq ↦ by
          by_cases hqlt : q < totalW
          · rw [readBit_of_lt Y hqlt]
            exact hA ⟨q, hqlt⟩ fun i hi ↦ by
              have hv : i.val + 1 = q := congrArg Fin.val hi; omega
          · rw [readBit_of_le Y (not_lt.mp hqlt)]
        have hqs_eq : qs'.map (readBit Y) = s.1.map (readBit (Y ∘ e)) := by
          simp only [qs', List.map_map]
          refine List.map_congr_left fun q hq ↦ ?_
          have hqW := hs_wf.2.2 q hq
          simp only [Function.comp_apply]
          rw [readBit_of_lt Y (by omega), readBit_of_lt (Y ∘ e) hqW]; rfl
        have hqs'_len_eq : qs'.length = C.queryWidth + 1 := by simp [qs', hs_wf.1]
        have hdisjA : ∀ q ∈ qs', q < ancA ∨ ancA + 2 * (L + 1) * 2 ^ L ≤ q := fun q hq ↦ by
          obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
          exact Or.inl (by have := hs_wf.2.2 q₀ hq₀; omega)
        have hdisjB : ∀ q ∈ qs', q < ancB ∨ ancB + 2 * (L + 1) * 2 ^ L ≤ q := fun q hq ↦ by
          obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
          exact Or.inl (by have := hs_wf.2.2 q₀ hq₀; omega)
        have hA_run := readBit_classicalRun_ltTreeLayers (m := totalW) aBits hcap
          (by rw [hqs'_len_eq]; exact hmlt) (by rw [← hstr]; omega) hdisjA
          (fun q hq1 _ ↦ hY_off q (Or.inr hq1)) (x := Y)
        set YA := GateCode.classicalRun cmpA.flatten Y
        have hYA_qs : qs'.map (readBit YA) = qs'.map (readBit Y) :=
          List.map_congr_left fun q hq ↦ hA_run.2.2 q (hdisjA q hq)
        have hB_run := readBit_classicalRun_ltTreeLayers (m := totalW) bBits hcap
          (by rw [hqs'_len_eq]; exact hmlt) (by rw [← hstr]; omega) hdisjB
          (fun q hq1 _ ↦ by
            rw [hA_run.2.2 q (Or.inr (by rw [← hstr]; omega))]
            exact hY_off q (Or.inr (by omega))) (x := YA)
        set YB := GateCode.classicalRun cmpB.flatten YA
        have hlt_eqA : ltEqWire ancA stride L 0 < ancB := by
          simp only [ltEqWire_eq, ancB, cmpSize]; nlinarith
        have hlt_ltA : ltLtWire ancA stride L 0 < ancB := by
          simp only [ltLtWire_eq, ancB, cmpSize]; nlinarith
        have hlt_eqB : ltEqWire ancB stride L 0 < gtA := by
          simp only [ltEqWire_eq, gtA, cmpSize]; nlinarith
        have hlt_ltB : ltLtWire ancB stride L 0 < gtA := by
          simp only [ltLtWire_eq, gtA, cmpSize]; nlinarith
        have hYB_eqA : readBit YB (ltEqWire ancA stride L 0) =
            decide (lsbValue (s.1.map (readBit (Y ∘ e))) = a) := by
          rw [hB_run.2.2 _ (Or.inl hlt_eqA)]
          simpa only [hqs_eq, hqs'_len_eq, a] using hA_run.1
        have hYB_ltA : readBit YB (ltLtWire ancA stride L 0) =
            decide (lsbValue (s.1.map (readBit (Y ∘ e))) < a) := by
          rw [hB_run.2.2 _ (Or.inl hlt_ltA)]
          simpa only [hqs_eq, hqs'_len_eq, a] using hA_run.2.1
        have hYB_eqB : readBit YB (ltEqWire ancB stride L 0) =
            decide (lsbValue (s.1.map (readBit (Y ∘ e))) = b) := by
          simpa only [hYA_qs, hqs_eq, hqs'_len_eq, b] using hB_run.1
        have hYB_ltB : readBit YB (ltLtWire ancB stride L 0) =
            decide (lsbValue (s.1.map (readBit (Y ∘ e))) < b) := by
          simpa only [hYA_qs, hqs_eq, hqs'_len_eq, b] using hB_run.2.1
        have hYB_0 : readBit YB 0 = false := by
          rw [hB_run.2.2 0 (Or.inl (by omega)), hA_run.2.2 0 (Or.inl (by omega))]
          exact hY_off 0 (Or.inl rfl)
        have hYB_gtA : readBit YB gtA = false := by
          rw [hB_run.2.2 gtA (Or.inr (by rw [← hstr])),
            hA_run.2.2 gtA (Or.inr (by rw [← hstr]; omega))]
          exact hY_off gtA (Or.inr (by omega))
        have hYB_leB : readBit YB leB = false := by
          rw [hB_run.2.2 leB (Or.inr (by rw [← hstr]; omega)),
            hA_run.2.2 leB (Or.inr (by rw [← hstr]; omega))]
          exact hY_off leB (Or.inr (by omega))
        rw [List.flatten_append, List.flatten_append, GateCode.classicalRun_append,
          GateCode.classicalRun_append]
        change readBit (GateCode.classicalRun comb.flatten YB) 0 = _
        have hne_0_gtA : (0 : ℕ) ≠ gtA := by omega
        have hne_0_leB : (0 : ℕ) ≠ leB := by omega
        have hne_gtA_leB : gtA ≠ leB := by omega
        have hne_ltA_gtA : ltLtWire ancA stride L 0 ≠ gtA := by omega
        have hne_eqB_gtA : ltEqWire ancB stride L 0 ≠ gtA := by omega
        have hne_ltB_gtA : ltLtWire ancB stride L 0 ≠ gtA := by omega
        have hne_ltB_leB : ltLtWire ancB stride L 0 ≠ leB := by omega
        simp only [comb, List.flatten_cons, List.flatten_nil, List.singleton_append,
          List.append_nil, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
          GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
          List.all_cons, List.all_nil, Bool.and_true,
          show 0 < totalW by omega, show gtA < totalW by omega, show leB < totalW by omega,
          and_true, decide_true, Bool.true_and, hne_0_gtA, hne_0_leB, hne_gtA_leB,
          hne_gtA_leB.symm, hne_ltA_gtA, hne_eqB_gtA, hne_ltB_gtA,
          hne_ltB_leB, decide_false, Bool.false_and, Bool.xor_false, hYB_0, hYB_gtA, hYB_leB,
          Bool.false_xor, hYB_eqA, hYB_ltA, hYB_eqB, hYB_ltB]
        set u := lsbValue (s.1.map (readBit (Y ∘ e)))
        have hle_b (x y : ℕ) : (decide (x = y) ^^ decide (x < y)) = decide (x ≤ y) := by
          by_cases h1 : x = y
          · subst h1; simp
          · by_cases h2 : x < y
            · simp [h1, h2, le_of_lt h2]
            · simp [h1, h2, show ¬x ≤ y by omega]
        rw [hle_b u a, hle_b u b, Bool.xor_true]
        by_cases h1 : u ≤ a <;> by_cases h2 : u ≤ b <;> simp [h1, h2]; omega
      -- Step 4: Combine everything into the exact acceptance probability
      rw [LayeredOracleCircuit.acceptProb_eq]
      dsimp only [prefixIntervalCircuitCore]
      rw [LayeredOracleCircuit.runLayers_append, LayeredOracleCircuit.runLayers_append,
        LayeredOracleCircuit.runLayers_cons, LayeredOracleCircuit.runLayers_nil,
        OracleLayer.eval_gates]
      change measureProb
        (LayeredOracleCircuit.runLayers totalW O ((cmpA ++ cmpB ++ comb).map OracleLayer.gates)
          (LayeredOracleCircuit.runLayers totalW O preL
            (Circuit.eval (Circuit.ofCodes totalW initL) (ket (inputState totalW [])))))
        (accepting totalW) = _
      rw [hinit_state, hpre_state, runLayers_gates_map, Circuit.measureProb_eval_ofCodes hcl_post]
      simp_rw [padBlock_apply]
      have htot_pos : 0 < totalW := by omega
      have hterm : ∀ Y : Fin totalW → Bool,
          (if GateCode.classicalRun (cmpA ++ cmpB ++ comb).flatten Y ∈ accepting totalW then
            ‖if AgreeOff e Y (fun _ ↦ false) then
              (C.preQueryState O x r.val).ofLp (Y ∘ e) else 0‖ ^ 2
          else 0) =
          if AgreeOff e Y (fun _ ↦ false) then
            if a < lsbValue (s.1.map (readBit (Y ∘ e))) ∧ lsbValue (s.1.map (readBit (Y ∘ e))) ≤ b
            then ‖(C.preQueryState O x r.val).ofLp (Y ∘ e)‖ ^ 2 else 0
          else 0 := fun Y ↦ by
        by_cases hA : AgreeOff e Y (fun _ ↦ false)
        · rw [ite_eq_left hA, ite_eq_left hA]
          have hmem : GateCode.classicalRun (cmpA ++ cmpB ++ comb).flatten Y ∈ accepting totalW ↔
              a < lsbValue (s.1.map (readBit (Y ∘ e))) ∧
                lsbValue (s.1.map (readBit (Y ∘ e))) ≤ b := by
            rw [mem_accepting htot_pos,
              ← readBit_of_lt (GateCode.classicalRun (cmpA ++ cmpB ++ comb).flatten Y) htot_pos,
              hpost_bit Y hA, decide_eq_true_iff]
          exact if_congr hmem rfl rfl
        · simp [hA]
      simp_rw [hterm]
      rw [sum_agreeOff_comp e (fun _ ↦ false)
        (fun z ↦ if a < lsbValue (s.1.map (readBit z)) ∧ lsbValue (s.1.map (readBit z)) ≤ b
          then ‖(C.preQueryState O x r.val).ofLp z‖ ^ 2 else 0)]
      simp_rw [C.slotRoundIndexWeight_eq_preQueryState hC O x r j]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      set u := lsbValue (s.1.map (readBit z))
      have hu_lt : u < 2 ^ (C.queryWidth + 1) := by
        have := lsbValue_lt_two_pow (s.1.map (readBit z))
        rwa [List.length_map, hs_wf.1] at this
      by_cases hcond : a < u ∧ u ≤ b
      · have hu1 : 1 ≤ u := by omega
        set i₀ : Fin (2 ^ (C.queryWidth + 1) - 1) := ⟨u - 1, by omega⟩
        have hi₀_mem : i₀ ∈ Finset.univ.filter
            (fun i : Fin (2 ^ (C.queryWidth + 1) - 1) ↦ a ≤ i.val ∧ i.val < b) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, i₀]; omega
        rw [ite_eq_left hcond, Finset.sum_eq_single i₀]
        · have hsq : (LayeredOracleCircuit.slotQueryTuple C.queryWidth C.effectiveSlots
              (C.paddedSegments[r.val]'(C.length_paddedSegments.symm ▸ r.isLt)).2 z j).1 =
              some i₀ := by
            rw [LayeredOracleCircuit.slotQueryTuple_apply, hs_get]
            dsimp only
            rw [dite_eq_left (⟨hu1, hu_lt⟩ : 1 ≤ u ∧ u < 2 ^ (C.queryWidth + 1))]
          rw [ite_eq_left hsq]
        · intro i _ hne
          have hsq : (LayeredOracleCircuit.slotQueryTuple C.queryWidth C.effectiveSlots
              (C.paddedSegments[r.val]'(C.length_paddedSegments.symm ▸ r.isLt)).2 z j).1 ≠
              some i := by
            rw [LayeredOracleCircuit.slotQueryTuple_apply, hs_get]
            dsimp only
            rw [dite_eq_left (⟨hu1, hu_lt⟩ : 1 ≤ u ∧ u < 2 ^ (C.queryWidth + 1))]
            exact fun h ↦ hne (Option.some.inj h).symm
          rw [ite_eq_right hsq]
        · intro hm; exact absurd hi₀_mem hm
      · rw [ite_eq_right hcond]
        symm
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi' := (Finset.mem_filter.mp hi).2
        have hsq : (LayeredOracleCircuit.slotQueryTuple C.queryWidth C.effectiveSlots
            (C.paddedSegments[r.val]'(C.length_paddedSegments.symm ▸ r.isLt)).2 z j).1 ≠
            some i := by
          rw [LayeredOracleCircuit.slotQueryTuple_apply, hs_get]
          dsimp only
          split_ifs with h1
          · intro h
            have heq := congrArg Fin.val (Option.some.inj h)
            dsimp only at heq
            exact hcond ⟨by omega, by omega⟩
          · simp
        rw [ite_eq_right hsq]

/-! ### Part 5: Polynomial-Time Computability of `prefixIntervalCircuit` -/

private lemma computableInPolyTime_oracleLayerToSum :
    ComputableInPolyTime
      (fun L : OracleLayer ↦ match L with | .gates gs => Sum.inl gs | .query sl => Sum.inr sl)
      encOracleLayer (encSum (encList encGateCode) (encList encOracleSlot)) :=
  ComputableInPolyTime.id'.of_enc_eq fun L ↦ by cases L <;> rfl

/-- Polynomial-time computability of `OracleLayer.isQuery`. -/
lemma computableInPolyTime_isQuery :
    ComputableInPolyTime OracleLayer.isQuery encOracleLayer encBool := by
  have h := (ComputableInPolyTime.sumElim
      (encA := encList encGateCode) (encB := encList encOracleSlot) (encC := encBool)
      (ComputableInPolyTime.const false) (ComputableInPolyTime.const true)).comp
      computableInPolyTime_oracleLayerToSum
  exact h.of_enc_eq fun L ↦ by cases L <;> simp

/-- Polynomial-time computability of `shiftOracleLayer`. -/
lemma computableInPolyTime_shiftOracleLayer :
    ComputableInPolyTime (fun p : ℕ × OracleLayer ↦ shiftOracleLayer p.1 p.2)
      (encPair encUnary encOracleLayer) encOracleLayer := by
  let encP := encPair encUnary encOracleLayer
  have ho : ComputableInPolyTime (fun p : ℕ × OracleLayer ↦ p.1) encP encUnary :=
    ComputableInPolyTime.id'.fst'
  have hL : ComputableInPolyTime (fun p : ℕ × OracleLayer ↦ p.2) encP encOracleLayer :=
    ComputableInPolyTime.id'.snd'
  have hshiftGate : ComputableInPolyTime (fun q : ℕ × GateCode ↦ q.2.shift q.1)
      (encPair encUnary encGateCode) encGateCode := by
    have h1 : ComputableInPolyTime (fun q : ℕ × GateCode ↦ q.1) (encPair encUnary encGateCode)
        encUnary := ComputableInPolyTime.id'.fst'
    have h2 : ComputableInPolyTime (fun q : ℕ × GateCode ↦ q.2) (encPair encUnary encGateCode)
        encGateCode := ComputableInPolyTime.id'.snd'
    have hcs : ComputableInPolyTime (fun q : ℕ × GateCode ↦ q.2.2.2.map (· + q.1))
        (encPair encUnary encGateCode) (encList encUnary) :=
      ComputableInPolyTime.mapWith
        (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'.snd'
          ComputableInPolyTime.id'.fst') h1 h2.snd'.snd'
    exact h2.fst'.prod ((ComputableInPolyTime.unary_add' h2.snd'.fst' h1).prod hcs)
  have hshiftSlot : ComputableInPolyTime (fun q : ℕ × OracleSlot ↦ shiftOracleSlot q.1 q.2)
      (encPair encUnary encOracleSlot) encOracleSlot := by
    have h1 : ComputableInPolyTime (fun q : ℕ × OracleSlot ↦ q.1) (encPair encUnary encOracleSlot)
        encUnary := ComputableInPolyTime.id'.fst'
    have h2 : ComputableInPolyTime (fun q : ℕ × OracleSlot ↦ q.2) (encPair encUnary encOracleSlot)
        encOracleSlot := ComputableInPolyTime.id'.snd'
    have hqs : ComputableInPolyTime (fun q : ℕ × OracleSlot ↦ q.2.1.map (· + q.1))
        (encPair encUnary encOracleSlot) (encList encUnary) :=
      ComputableInPolyTime.mapWith
        (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'.snd'
          ComputableInPolyTime.id'.fst') h1 h2.fst'
    exact hqs.prod (ComputableInPolyTime.unary_add' h2.snd' h1)
  have hleft : ComputableInPolyTime
      (fun q : (ℕ × OracleLayer) × List GateCode ↦
        OracleLayer.gates (q.2.map (GateCode.shift q.1.1)))
      (encPair encP (encList encGateCode)) encOracleLayer :=
    LayeredOracleCircuit.computableInPolyTime_oracleLayer_gates
      (ComputableInPolyTime.mapWith hshiftGate
        (ho.comp ComputableInPolyTime.id'.fst') ComputableInPolyTime.id'.snd')
  have hright : ComputableInPolyTime
      (fun q : (ℕ × OracleLayer) × List OracleSlot ↦
        OracleLayer.query (q.2.map (shiftOracleSlot q.1.1)))
      (encPair encP (encList encOracleSlot)) encOracleLayer :=
    LayeredOracleCircuit.computableInPolyTime_oracleLayer_query
      (ComputableInPolyTime.mapWith hshiftSlot
        (ho.comp ComputableInPolyTime.id'.fst') ComputableInPolyTime.id'.snd')
  have hsum := ComputableInPolyTime.sumElimWithInput
    (left := fun p gs ↦ OracleLayer.gates (gs.map (GateCode.shift p.1)))
    (right := fun p sl ↦ OracleLayer.query (sl.map (shiftOracleSlot p.1)))
    (computableInPolyTime_oracleLayerToSum.comp hL) hleft hright
  exact hsum.of_enc_eq fun ⟨o, L⟩ ↦ by cases L <;> rfl

private abbrev PrefixInTy := LayeredOracleCircuit × List Bool × ℕ × ℕ × List Bool × List Bool

/-- Polynomial-time computability of `prefixIntervalCircuit`. -/
theorem computableInPolyTime_prefixIntervalCircuit :
    ComputableInPolyTime
      (fun p : LayeredOracleCircuit × List Bool × ℕ × ℕ × List Bool × List Bool ↦
        prefixIntervalCircuit p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encPair encLayeredOracleCircuit
        (encPair encBits (encPair encUnary (encPair encUnary (encPair encBits encBits)))))
      encLayeredOracleCircuit := by
  open scoped LayeredOracleCircuit in
  let encIn : PrefixInTy ↪ List Bool :=
    encPair encLayeredOracleCircuit
      (encPair encBits (encPair encUnary (encPair encUnary (encPair encBits encBits))))
  have hC : ComputableInPolyTime (fun p : PrefixInTy ↦ p.1) encIn encLayeredOracleCircuit :=
    ComputableInPolyTime.id'.fst'
  have hx : ComputableInPolyTime (fun p : PrefixInTy ↦ p.2.1) encIn encBits :=
    ComputableInPolyTime.id'.snd'.fst'
  have hr : ComputableInPolyTime (fun p : PrefixInTy ↦ p.2.2.1) encIn encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.fst'
  have hj : ComputableInPolyTime (fun p : PrefixInTy ↦ p.2.2.2.1) encIn encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.snd'.fst'
  have ha : ComputableInPolyTime (fun p : PrefixInTy ↦ p.2.2.2.2.1) encIn encBits :=
    ComputableInPolyTime.id'.snd'.snd'.snd'.snd'.fst'
  have hb : ComputableInPolyTime (fun p : PrefixInTy ↦ p.2.2.2.2.2) encIn encBits :=
    ComputableInPolyTime.id'.snd'.snd'.snd'.snd'.snd'
  have hlayers : ComputableInPolyTime (fun p : PrefixInTy ↦ p.1.layers)
      encIn (encList encOracleLayer) := by fun_prop
  have hqpos : ComputableInPolyTime (fun p : PrefixInTy ↦ queryPositions p.1.layers)
      encIn (encList encUnary) := by
    have hlen : ComputableInPolyTime (fun p : PrefixInTy ↦ p.1.layers.length) encIn encUnary := by
      fun_prop
    refine ComputableInPolyTime.filterWithInput (hlen.trans ComputableInPolyTime.range) ?_
    have hget := ComputableInPolyTime.listGetDWithInput
      (hlayers.comp ComputableInPolyTime.id'.fst') ComputableInPolyTime.id'.snd' (.gates [])
    exact computableInPolyTime_isQuery.comp hget
  have hposOpt : ComputableInPolyTime (fun p : PrefixInTy ↦ (queryPositions p.1.layers)[p.2.2.1]?)
      encIn (encOption encUnary) :=
    ComputableInPolyTime.getElem? hqpos hr
  let encPIdx := encPair encIn encUnary
  have hp1 : ComputableInPolyTime (fun q : PrefixInTy × ℕ ↦ q.1) encPIdx encIn :=
    ComputableInPolyTime.id'.fst'
  have hidx : ComputableInPolyTime (fun q : PrefixInTy × ℕ ↦ q.2) encPIdx encUnary :=
    ComputableInPolyTime.id'.snd'
  have hslots : ComputableInPolyTime
      (fun q : PrefixInTy × ℕ ↦ layerSlots (q.1.1.layers.getD q.2 (.gates [])))
      encPIdx (encList encOracleSlot) := by
    have hget := ComputableInPolyTime.listGetDWithInput (hlayers.comp hp1) hidx (.gates [])
    have hextract : ComputableInPolyTime layerSlots encOracleLayer (encList encOracleSlot) :=
      ((ComputableInPolyTime.sumElim
        (encA := encList encGateCode) (encB := encList encOracleSlot)
        (encC := encList encOracleSlot)
        (ComputableInPolyTime.const []) ComputableInPolyTime.id').comp
        computableInPolyTime_oracleLayerToSum).of_enc_eq fun L ↦ by cases L <;> rfl
    exact hextract.comp hget
  have hslotOpt : ComputableInPolyTime
      (fun q : PrefixInTy × ℕ ↦ (layerSlots (q.1.1.layers.getD q.2 (.gates [])))[q.1.2.2.2.1]?)
      encPIdx (encOption encOracleSlot) :=
    ComputableInPolyTime.getElem? hslots (hj.comp hp1)
  have hcore : ComputableInPolyTime
      (fun z : (PrefixInTy × ℕ) × OracleSlot ↦
        prefixIntervalCircuitCore z.1.1.1 z.1.1.2.1 z.1.2 z.2
          z.1.1.2.2.2.2.1 z.1.1.2.2.2.2.2)
      (encPair encPIdx encOracleSlot) encLayeredOracleCircuit := by
    let encZ := encPair encPIdx encOracleSlot
    have hz1 : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦ z.1) encZ encPIdx :=
      ComputableInPolyTime.id'.fst'
    have hs : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦ z.2)
        encZ encOracleSlot := ComputableInPolyTime.id'.snd'
    have hp : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦ z.1.1) encZ encIn :=
      hp1.comp hz1
    have hidx' : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦ z.1.2)
        encZ encUnary := hidx.comp hz1
    have hW : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦ z.1.1.1.width)
        encZ encUnary := by have := hC.comp hp; fun_prop
    have hm : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦ z.1.1.1.queryWidth)
        encZ encUnary := by have := hC.comp hp; fun_prop
    have hL : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦
        Nat.clog 2 (z.1.1.1.queryWidth + 1)) encZ encUnary :=
      computableInPolyTime_clog2.comp (ComputableInPolyTime.unary_add' hm
        (ComputableInPolyTime.const 1))
    have hcap : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦
        2 * (z.1.1.1.queryWidth + 1) + 2) encZ encUnary := by fun_prop
    have hstr : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦
        cappedPow2 (2 * (z.1.1.1.queryWidth + 1) + 2) (Nat.clog 2 (z.1.1.1.queryWidth + 1)))
        encZ encUnary :=
      computableInPolyTime_cappedPow2.comp (hcap.prod hL)
    have hcmpSz : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦
        2 * (Nat.clog 2 (z.1.1.1.queryWidth + 1) + 1) *
          cappedPow2 (2 * (z.1.1.1.queryWidth + 1) + 2) (Nat.clog 2 (z.1.1.1.queryWidth + 1)))
        encZ encUnary := by fun_prop
    have hancA : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦ 1 + z.1.1.1.width)
        encZ encUnary := by fun_prop
    have hancB : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦
        1 + z.1.1.1.width + 2 * (Nat.clog 2 (z.1.1.1.queryWidth + 1) + 1) *
          cappedPow2 (2 * (z.1.1.1.queryWidth + 1) + 2) (Nat.clog 2 (z.1.1.1.queryWidth + 1)))
        encZ encUnary := by fun_prop
    have hgtA : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦
        1 + z.1.1.1.width +
          2 * (Nat.clog 2 (z.1.1.1.queryWidth + 1) + 1) *
            cappedPow2 (2 * (z.1.1.1.queryWidth + 1) + 2) (Nat.clog 2 (z.1.1.1.queryWidth + 1)) +
          2 * (Nat.clog 2 (z.1.1.1.queryWidth + 1) + 1) *
            cappedPow2 (2 * (z.1.1.1.queryWidth + 1) + 2) (Nat.clog 2 (z.1.1.1.queryWidth + 1)))
        encZ encUnary := by fun_prop
    have hleB : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦
        1 + z.1.1.1.width +
          2 * (Nat.clog 2 (z.1.1.1.queryWidth + 1) + 1) *
            cappedPow2 (2 * (z.1.1.1.queryWidth + 1) + 2) (Nat.clog 2 (z.1.1.1.queryWidth + 1)) +
          2 * (Nat.clog 2 (z.1.1.1.queryWidth + 1) + 1) *
            cappedPow2 (2 * (z.1.1.1.queryWidth + 1) + 2) (Nat.clog 2 (z.1.1.1.queryWidth + 1)) + 1)
        encZ encUnary := by fun_prop
    have htotalW : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦
        1 + z.1.1.1.width +
          2 * (Nat.clog 2 (z.1.1.1.queryWidth + 1) + 1) *
            cappedPow2 (2 * (z.1.1.1.queryWidth + 1) + 2) (Nat.clog 2 (z.1.1.1.queryWidth + 1)) +
          2 * (Nat.clog 2 (z.1.1.1.queryWidth + 1) + 1) *
            cappedPow2 (2 * (z.1.1.1.queryWidth + 1) + 2) (Nat.clog 2 (z.1.1.1.queryWidth + 1)) +
          1 + 1) encZ encUnary := by fun_prop
    have hqs' : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦ z.2.1.map (· + 1))
        encZ (encList encUnary) :=
      (ComputableInPolyTime.map
        (by fun_prop : ComputableInPolyTime (· + 1) encUnary encUnary)).comp hs.fst'
    have hinitL : ComputableInPolyTime
        (fun z : (PrefixInTy × ℕ) × OracleSlot ↦
          [OracleLayer.gates (((List.range z.1.1.1.width).filter fun i ↦
            z.1.1.2.1.getD i false).map fun i ↦ ((false, 1 + i, []) : GateCode))])
        encZ (encList encOracleLayer) := by
      have hxList : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦ z.1.1.2.1)
          encZ (encList encBool) := (bits_encList_polyTime encBool).1.comp (hx.comp hp)
      have hflt : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦
          (List.range z.1.1.1.width).filter fun i ↦ z.1.1.2.1.getD i false)
          encZ (encList encUnary) :=
        ComputableInPolyTime.filterWithInput (hW.trans ComputableInPolyTime.range)
          (ComputableInPolyTime.listGetDWithInput (hxList.comp ComputableInPolyTime.id'.fst')
            ComputableInPolyTime.id'.snd' false)
      have hmap : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦
          ((List.range z.1.1.1.width).filter fun i ↦ z.1.1.2.1.getD i false).map fun i ↦
            ((false, 1 + i, []) : GateCode)) encZ (encList encGateCode) :=
        (ComputableInPolyTime.map (by fun_prop : ComputableInPolyTime
          (fun i : ℕ ↦ ((false, 1 + i, []) : GateCode)) encUnary encGateCode)).comp hflt
      exact ComputableInPolyTime.cons'
        (LayeredOracleCircuit.computableInPolyTime_oracleLayer_gates hmap)
        (ComputableInPolyTime.const [])
    have hpreL : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦
        (z.1.1.1.layers.take z.1.2).map (shiftOracleLayer 1)) encZ (encList encOracleLayer) := by
      have htake := ComputableInPolyTime.listTakeWithInput (hlayers.comp hp) hidx'
      have hsh1 : ComputableInPolyTime (shiftOracleLayer 1) encOracleLayer encOracleLayer :=
        computableInPolyTime_shiftOracleLayer.comp
          ((ComputableInPolyTime.const 1).prod ComputableInPolyTime.id')
      exact (ComputableInPolyTime.map hsh1).comp htake
    have hcmpA := computableInPolyTime_ltTreeLayers hcap hqs' (ha.comp hp) hancA hL
    have hcmpB := computableInPolyTime_ltTreeLayers hcap hqs' (hb.comp hp) hancB hL
    have hcomb : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦
        let m := z.1.1.1.queryWidth
        let L := Nat.clog 2 (m + 1)
        let stride := cappedPow2 (2 * (m + 1) + 2) L
        let cmpSize := 2 * (L + 1) * stride
        let ancA := 1 + z.1.1.1.width
        let ancB := ancA + cmpSize
        let gtA := ancB + cmpSize
        let leB := gtA + 1
        [ [((false, gtA, [ltEqWire ancA stride L 0]) : GateCode)],
          [((false, gtA, [ltLtWire ancA stride L 0]) : GateCode)],
          [((false, gtA, []) : GateCode)],
          [((false, leB, [ltEqWire ancB stride L 0]) : GateCode)],
          [((false, leB, [ltLtWire ancB stride L 0]) : GateCode)],
          [((false, 0, [gtA, leB]) : GateCode)] ])
        encZ (encList (encList encGateCode)) := by
      dsimp only
      have heqA : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦
          ltEqWire (1 + z.1.1.1.width)
            (cappedPow2 (2 * (z.1.1.1.queryWidth + 1) + 2) (Nat.clog 2 (z.1.1.1.queryWidth + 1)))
            (Nat.clog 2 (z.1.1.1.queryWidth + 1)) 0) encZ encUnary := by
        simp only [ltEqWire_eq]; fun_prop
      have hltA : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦
          ltLtWire (1 + z.1.1.1.width)
            (cappedPow2 (2 * (z.1.1.1.queryWidth + 1) + 2) (Nat.clog 2 (z.1.1.1.queryWidth + 1)))
            (Nat.clog 2 (z.1.1.1.queryWidth + 1)) 0) encZ encUnary := by
        simp only [ltLtWire_eq]; fun_prop
      have heqB : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦
          ltEqWire (1 + z.1.1.1.width + 2 * (Nat.clog 2 (z.1.1.1.queryWidth + 1) + 1) *
              cappedPow2 (2 * (z.1.1.1.queryWidth + 1) + 2) (Nat.clog 2 (z.1.1.1.queryWidth + 1)))
            (cappedPow2 (2 * (z.1.1.1.queryWidth + 1) + 2) (Nat.clog 2 (z.1.1.1.queryWidth + 1)))
            (Nat.clog 2 (z.1.1.1.queryWidth + 1)) 0) encZ encUnary := by
        simp only [ltEqWire_eq]; fun_prop
      have hltB : ComputableInPolyTime (fun z : (PrefixInTy × ℕ) × OracleSlot ↦
          ltLtWire (1 + z.1.1.1.width + 2 * (Nat.clog 2 (z.1.1.1.queryWidth + 1) + 1) *
              cappedPow2 (2 * (z.1.1.1.queryWidth + 1) + 2) (Nat.clog 2 (z.1.1.1.queryWidth + 1)))
            (cappedPow2 (2 * (z.1.1.1.queryWidth + 1) + 2) (Nat.clog 2 (z.1.1.1.queryWidth + 1)))
            (Nat.clog 2 (z.1.1.1.queryWidth + 1)) 0) encZ encUnary := by
        simp only [ltLtWire_eq]; fun_prop
      fun_prop
    have hgateMap : ComputableInPolyTime (fun ls : List (List GateCode) ↦
        ls.map OracleLayer.gates) (encList (encList encGateCode)) (encList encOracleLayer) :=
      ComputableInPolyTime.map
        (LayeredOracleCircuit.computableInPolyTime_oracleLayer_gates ComputableInPolyTime.id')
    have hpostL := hgateMap.comp
      (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hcmpA hcmpB) hcomb)
    have hallL := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hinitL hpreL) hpostL
    unfold prefixIntervalCircuitCore
    dsimp only
    exact encLayeredOracleCircuit_mk_polyTime htotalW hm hallL
  let trivC : LayeredOracleCircuit := { width := 1, queryWidth := 0, layers := [] }
  have hinner : ComputableInPolyTime
      (fun q : PrefixInTy × ℕ ↦
        ((layerSlots (q.1.1.layers.getD q.2 (.gates [])))[q.1.2.2.2.1]?).elim
          trivC fun s ↦ prefixIntervalCircuitCore q.1.1 q.1.2.1 q.2 s
            q.1.2.2.2.2.1 q.1.2.2.2.2.2)
      encPIdx encLayeredOracleCircuit :=
    ComputableInPolyTime.optionElimWithInput hslotOpt (ComputableInPolyTime.const trivC) hcore
  unfold prefixIntervalCircuit
  dsimp only
  exact ComputableInPolyTime.optionElimWithInput hposOpt (ComputableInPolyTime.const trivC) hinner

end Papers.arxiv_2608_19158
