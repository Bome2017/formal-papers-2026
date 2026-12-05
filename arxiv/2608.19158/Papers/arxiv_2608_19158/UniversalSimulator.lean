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

public import Papers.arxiv_2608_19158.UniversalQuantum

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Data.List.GetD

/-!
# Universal Layered Quantum Simulator: Builder, Grid Encoder, and Control Readout

Building on the exact routing and gate-execution primitives of `UniversalQuantum.lean`, this module
assembles the polynomial-time uniform universal layered quantum circuit `universalLayeredSimFromW`
and grid-routing encoder `encodeGridCircuitFromW`, proving under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* `depth_universalLayeredSimFromW`: exact parallel depth `D * (12 * p + 36)`,
* `computableInPolyTime_universalLayeredSimFromW` and `computableInPolyTime_encodeGridCircuitFromW`:
  polynomial-time uniformity of both the universal circuit builder and the grid encoder,
* `portOfWire_eq_some_iff` and `getD_encodeGridCircuitFromW_*`: exact wire-port bijection and
  coordinate-wise readout of all classical control bits.

Soundness (`acceptProb_universalLayeredSim`) and the universal `PromiseBQP` / `PromiseQNC` promise
problems are proved in `UniversalSimSoundness.lean`.

## Main definitions

* `Papers.arxiv_2608_19158.universalLayeredSimFromW`, `encodeGridCircuitFromW`.

## Main results

* `Papers.arxiv_2608_19158.depth_universalLayeredSimFromW`.
* `Papers.arxiv_2608_19158.computableInPolyTime_universalLayeredSimFromW`.
* `Papers.arxiv_2608_19158.computableInPolyTime_encodeGridCircuitFromW`.
* `Papers.arxiv_2608_19158.portOfWire_eq_some_iff`.
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Wire Layout and Polynomial-Time Universal Circuit Builder -/

/-- Number of classical control bits per macro-layer for width `W`. -/
@[expose] def univStrideW (W : ℕ) : ℕ := 8 * W * W + 4 * W

/-- Total classical input length for a grid-encoded circuit of width `W` and depth `D`. -/
@[expose] def univInputLenW (W D : ℕ) : ℕ := W + D * univStrideW W

/-- Base control wire for macro-layer `ℓ`. -/
@[expose] def univLayerCtrlW (W ℓ : ℕ) : ℕ := W + ℓ * univStrideW W

/-- Base row-control wire for row `i < W` in layer `ℓ` (`+0`: active, `+1..+4W-1`: tree). -/
@[expose] def univRowCtrlW (W ℓ i : ℕ) : ℕ := univLayerCtrlW W ℓ + i * (4 * W)

/-- Base column-control wire for port `k < 4 * W` in layer `ℓ` (`+0`: active, `+1..+W-1`: tree). -/
@[expose] def univColCtrlW (W ℓ k : ℕ) : ℕ := univLayerCtrlW W ℓ + 4 * W * W + k * W

/-- Base gate-mode control wire for slot `g < W` in layer `ℓ` (`+0..+3`: H/NOT/CNOT/Toffoli). -/
@[expose] def univGateCtrlW (W ℓ g : ℕ) : ℕ := univLayerCtrlW W ℓ + 8 * W * W + 4 * g

/-- Reusable routing grid ancilla `(i, k)` (`i < W, k < 4 * W`). -/
@[expose] def univGridWireW (W D i k : ℕ) : ℕ := univInputLenW W D + i * (4 * W) + k

/-- Reusable gate-slot port ancilla `k < 4 * W`. -/
@[expose] def univPortWireW (W D k : ℕ) : ℕ := univInputLenW W D + 4 * W * W + k

/-- Reusable Toffoli scratch ancilla for slot `g < W`. -/
@[expose] def univTmpWireW (W D g : ℕ) : ℕ := univInputLenW W D + 4 * W * W + 4 * W + g

/-- Fresh per-layer-slot Hadamard ancilla `(ℓ, g)` (`ℓ < D, g < W`). -/
@[expose] def univHAncWireW (W D ℓ g : ℕ) : ℕ := univInputLenW W D + 4 * W * W + 5 * W + ℓ * W + g

/-- Total qubit width of the universal layered simulator for width `W` and depth `D`. -/
@[expose] def univWidthW (W D : ℕ) : ℕ := univInputLenW W D + 4 * W * W + 5 * W + D * W

lemma univStrideW_eq (W : ℕ) : univStrideW W = 8 * W * W + 4 * W := rfl

lemma univInputLenW_eq (W D : ℕ) : univInputLenW W D = W + D * univStrideW W := rfl

lemma univLayerCtrlW_eq (W ℓ : ℕ) : univLayerCtrlW W ℓ = W + ℓ * univStrideW W := rfl

lemma univRowCtrlW_eq (W ℓ i : ℕ) : univRowCtrlW W ℓ i = univLayerCtrlW W ℓ + i * (4 * W) := rfl

lemma univColCtrlW_eq (W ℓ k : ℕ) :
    univColCtrlW W ℓ k = univLayerCtrlW W ℓ + 4 * W * W + k * W := rfl

lemma univGateCtrlW_eq (W ℓ g : ℕ) :
    univGateCtrlW W ℓ g = univLayerCtrlW W ℓ + 8 * W * W + 4 * g := rfl

lemma univGridWireW_eq (W D i k : ℕ) :
    univGridWireW W D i k = univInputLenW W D + i * (4 * W) + k := rfl

lemma univPortWireW_eq (W D k : ℕ) :
    univPortWireW W D k = univInputLenW W D + 4 * W * W + k := rfl

lemma univTmpWireW_eq (W D g : ℕ) :
    univTmpWireW W D g = univInputLenW W D + 4 * W * W + 4 * W + g := rfl

lemma univHAncWireW_eq (W D ℓ g : ℕ) :
    univHAncWireW W D ℓ g = univInputLenW W D + 4 * W * W + 5 * W + ℓ * W + g := rfl

lemma univWidthW_eq (W D : ℕ) :
    univWidthW W D = univInputLenW W D + 4 * W * W + 5 * W + D * W := rfl

/-- Capped-power version of `routeTreeLevel` for direct `ComputableInPolyTime` synthesis. -/
def routeTreeLevelFromW (cap h leafBase step ctrlBase r : ℕ) : List (List GateCode) :=
  let s := cappedPow2 cap (h - 1 - r)
  let nodes := List.range (cappedPow2 cap r)
  [ nodes.map fun j ↦
      (false, leafBase + j * (2 * s) * step, [leafBase + (j * (2 * s) + s) * step]),
    nodes.map fun j ↦
      (false, leafBase + (j * (2 * s) + s) * step,
        [ctrlBase + (cappedPow2 cap r - 1 + j), leafBase + j * (2 * s) * step]),
    nodes.map fun j ↦
      (false, leafBase + j * (2 * s) * step, [leafBase + (j * (2 * s) + s) * step]) ]

lemma routeTreeLevelFromW_eq {cap h leafBase step ctrlBase r : ℕ}
    (hcap : 2 ^ h ≤ cap) (hr : r < h) :
    routeTreeLevelFromW cap h leafBase step ctrlBase r =
      routeTreeLevel h leafBase step ctrlBase r := by
  have h1 : cappedPow2 cap (h - 1 - r) = 2 ^ (h - 1 - r) := by
    rw [cappedPow2_eq]
    exact min_eq_right ((Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega)).trans hcap)
  have h2 : cappedPow2 cap r = 2 ^ r := by
    rw [cappedPow2_eq]
    exact min_eq_right ((Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega)).trans hcap)
  simp [routeTreeLevelFromW, routeTreeLevel_eq, h1, h2]

/-- Capped-power version of `routeBit` for direct `ComputableInPolyTime` synthesis. -/
def routeBitFromW (cap h k r j : ℕ) : Bool :=
  decide (k / cappedPow2 cap (h - r) = j) && decide (k / cappedPow2 cap (h - 1 - r) % 2 = 1)

lemma routeBitFromW_eq {cap h k r j : ℕ} (hcap : 2 ^ h ≤ cap) :
    routeBitFromW cap h k r j = routeBit h k r j := by
  have h1 : cappedPow2 cap (h - r) = 2 ^ (h - r) := by
    rw [cappedPow2_eq]
    exact min_eq_right ((Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega)).trans hcap)
  have h2 : cappedPow2 cap (h - 1 - r) = 2 ^ (h - 1 - r) := by
    rw [cappedPow2_eq]
    exact min_eq_right ((Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega)).trans hcap)
  simp [routeBitFromW, routeBit_eq, h1, h2]

/-- Parallel row-active `CSWAP` layers (depth 3). -/
@[expose] def univRowActiveLayers (W D ℓ : ℕ) : List (List GateCode) :=
  (List.range 3).map fun s ↦
    (List.range W).flatMap fun i ↦
      (cswapLayers (univRowCtrlW W ℓ i) i (univGridWireW W D i 0)).getD s []

/-- Parallel row-tree routing layers (depth `3 * (p + 2)`). -/
@[expose] def univRowTreeLayers (p W D ℓ : ℕ) : List (List GateCode) :=
  (List.range (p + 2)).flatMap fun r ↦
    (List.range 3).map fun s ↦
      (List.range W).flatMap fun i ↦
        (routeTreeLevelFromW (4 * W) (p + 2) (univGridWireW W D i 0) 1
          (univRowCtrlW W ℓ i + 1) r).getD s []

/-- Parallel column-tree unrouting layers (depth `3 * p`, reversed per-column trees). -/
@[expose] def univColTreeLayers (p W D ℓ : ℕ) : List (List GateCode) :=
  ((List.range p).flatMap fun r ↦
    (List.range 3).map fun s ↦
      (List.range (4 * W)).flatMap fun k ↦
        (routeTreeLevelFromW (4 * W) p (univGridWireW W D 0 k) (4 * W)
          (univColCtrlW W ℓ k + 1) r).getD s []).reverse.map List.reverse

/-- Parallel column-active `CSWAP` layers (depth 3). -/
@[expose] def univColActiveLayers (W D ℓ : ℕ) : List (List GateCode) :=
  (List.range 3).map fun s ↦
    (List.range (4 * W)).flatMap fun k ↦
      (cswapLayers (univColCtrlW W ℓ k) (univPortWireW W D k) (univGridWireW W D 0 k)).getD s []

/-- Full forward routing block for macro-layer `ℓ` (depth `6 * p + 12`). -/
@[expose] def univRouteLayers (p W D ℓ : ℕ) : List (List GateCode) :=
  univRowActiveLayers W D ℓ ++ univRowTreeLayers p W D ℓ ++
    univColTreeLayers p W D ℓ ++ univColActiveLayers W D ℓ

/-- Parallel gate execution block for macro-layer `ℓ` (depth 12). -/
@[expose] def univExecLayers (W D ℓ : ℕ) : List (List GateCode) :=
  (List.range 12).map fun s ↦
    (List.range W).flatMap fun g ↦
      (execSlotLayers
        (univPortWireW W D (3 * g))
        (univPortWireW W D (3 * g + 1))
        (univPortWireW W D (3 * g + 2))
        (univGateCtrlW W ℓ g)
        (univGateCtrlW W ℓ g + 1)
        (univGateCtrlW W ℓ g + 2)
        (univGateCtrlW W ℓ g + 3)
        (univTmpWireW W D g)
        (univHAncWireW W D ℓ g)).getD s []

/-- Complete macro-layer `ℓ`: route, execute all `W` gate slots in parallel, unroute. -/
@[expose] def univMacroLayer (p W D ℓ : ℕ) : List (List GateCode) :=
  let rt := univRouteLayers p W D ℓ
  rt ++ univExecLayers W D ℓ ++ rt.reverse.map List.reverse

/-- Universal layered quantum circuit simulating any width-`W = 2^p`, depth-`D` layered circuit. -/
@[expose] def universalLayeredSimFromW (p W D : ℕ) : LayeredCircuit where
  width := univWidthW W D
  layers := (List.range D).flatMap (univMacroLayer p W D)

lemma univRowActiveLayers_eq (W D ℓ : ℕ) :
    univRowActiveLayers W D ℓ =
      (List.range 3).map fun s ↦
        (List.range W).flatMap fun i ↦
          (cswapLayers (univRowCtrlW W ℓ i) i (univGridWireW W D i 0)).getD s [] := rfl

lemma univRowTreeLayers_eq (p W D ℓ : ℕ) :
    univRowTreeLayers p W D ℓ =
      (List.range (p + 2)).flatMap fun r ↦
        (List.range 3).map fun s ↦
          (List.range W).flatMap fun i ↦
            (routeTreeLevelFromW (4 * W) (p + 2) (univGridWireW W D i 0) 1
              (univRowCtrlW W ℓ i + 1) r).getD s [] := rfl

lemma univColActiveLayers_eq (W D ℓ : ℕ) :
    univColActiveLayers W D ℓ =
      (List.range 3).map fun s ↦
        (List.range (4 * W)).flatMap fun k ↦
          (cswapLayers (univColCtrlW W ℓ k) (univPortWireW W D k)
            (univGridWireW W D 0 k)).getD s [] := rfl

lemma univRouteLayers_eq (p W D ℓ : ℕ) :
    univRouteLayers p W D ℓ =
      univRowActiveLayers W D ℓ ++ univRowTreeLayers p W D ℓ ++
        univColTreeLayers p W D ℓ ++ univColActiveLayers W D ℓ := rfl

lemma univExecLayers_eq (W D ℓ : ℕ) :
    univExecLayers W D ℓ =
      (List.range 12).map fun s ↦
        (List.range W).flatMap fun g ↦
          (execSlotLayers
            (univPortWireW W D (3 * g))
            (univPortWireW W D (3 * g + 1))
            (univPortWireW W D (3 * g + 2))
            (univGateCtrlW W ℓ g) (univGateCtrlW W ℓ g + 1)
            (univGateCtrlW W ℓ g + 2) (univGateCtrlW W ℓ g + 3)
            (univTmpWireW W D g) (univHAncWireW W D ℓ g)).getD s [] := rfl

lemma univMacroLayer_eq (p W D ℓ : ℕ) :
    univMacroLayer p W D ℓ =
      let rt := univRouteLayers p W D ℓ
      rt ++ univExecLayers W D ℓ ++ rt.reverse.map List.reverse := rfl

lemma universalLayeredSimFromW_eq (p W D : ℕ) :
    universalLayeredSimFromW p W D =
      { width := univWidthW W D, layers := (List.range D).flatMap (univMacroLayer p W D) } := rfl

lemma depth_universalLayeredSimFromW (p W D : ℕ) :
    (universalLayeredSimFromW p W D).depth = D * (12 * p + 36) := by
  rw [LayeredCircuit.depth_eq]
  simp only [universalLayeredSimFromW, List.length_flatMap, univMacroLayer, univRouteLayers,
    univRowActiveLayers, univRowTreeLayers, univColTreeLayers, univColActiveLayers, univExecLayers,
    List.length_append, List.length_map, List.length_reverse, List.length_range,
    List.map_const', List.sum_replicate, smul_eq_mul]
  ring

/-! ### Part 2: Polynomial-Time Grid-Routing Encoding `encodeGridCircuitFromW` -/

/-- Partial wire lookup from port index `k = 3 * idx + q` (`q < 3`) in a gate layer `layer`. -/
def wireOfPort (layer : List GateCode) (k : ℕ) : Option ℕ :=
  let idx := k / 3
  let q := k % 3
  if idx < layer.length then
    let ws := gateCodeWires (layer.getD idx (false, 0, []))
    if q < ws.length then some (ws.getD q 0) else none
  else none

/-- Partial port lookup for wire `i` in a gate layer `layer` (searching ports `0 .. 3 * W - 1`). -/
def portOfWire (W : ℕ) (layer : List GateCode) (i : ℕ) : Option ℕ :=
  (List.range (3 * W)).find? fun k ↦ wireOfPort layer k == some i

/-- `2^h` routing bits `[active] ++ treeBits` for target `opt : Option ℕ`. -/
def encodeRouteBitsFromW (cap h : ℕ) (opt : Option ℕ) : List Bool :=
  match opt with
  | none => List.replicate (cappedPow2 cap h) false
  | some target =>
    true :: (List.range h).flatMap fun r ↦
      (List.range (cappedPow2 cap r)).map fun j ↦ routeBitFromW cap h target r j

/-- Four classical gate-mode flags `[isH, isNot, isCnot, isTof]` for slot `g` of `layer`. -/
@[expose] def encodeGateFlags (layer : List GateCode) (g : ℕ) : List Bool :=
  if g < layer.length then
    let code := layer.getD g (false, 0, [])
    [code.1, !code.1 && (code.2.2.length == 0),
     !code.1 && (code.2.2.length == 1), !code.1 && (code.2.2.length == 2)]
  else [false, false, false, false]

lemma encodeGateFlags_eq (layer : List GateCode) (g : ℕ) :
    encodeGateFlags layer g =
      if g < layer.length then
        let code := layer.getD g (false, 0, [])
        [code.1, !code.1 && (code.2.2.length == 0),
         !code.1 && (code.2.2.length == 1), !code.1 && (code.2.2.length == 2)]
      else [false, false, false, false] := rfl

/-- Classical control bits for one layer `layer` of width `W = 2^p`. -/
def encodeLayerCtrlFromW (p W : ℕ) (layer : List GateCode) : List Bool :=
  ((List.range W).flatMap fun i ↦
    encodeRouteBitsFromW (4 * W) (p + 2) (portOfWire W layer i)) ++
  ((List.range (4 * W)).flatMap fun k ↦
    encodeRouteBitsFromW (4 * W) p (wireOfPort layer k)) ++
  ((List.range W).flatMap fun g ↦ encodeGateFlags layer g)

/-- Grid-routing classical input encoding of `(C, x)` for `universalLayeredSimFromW p W D`. -/
def encodeGridCircuitFromW (p W D : ℕ) (C : LayeredCircuit) (x : List Bool) : List Bool :=
  ((List.range W).map fun i ↦ x.getD i false) ++
  ((List.range D).flatMap fun ℓ ↦ encodeLayerCtrlFromW p W (C.layers.getD ℓ []))

lemma length_encodeRouteBitsFromW {cap h : ℕ} (hcap : 2 ^ h ≤ cap) (opt : Option ℕ) :
    (encodeRouteBitsFromW cap h opt).length = 2 ^ h := by
  cases opt with
  | none =>
    simp [encodeRouteBitsFromW, cappedPow2_eq, min_eq_right hcap]
  | some target =>
    simp only [encodeRouteBitsFromW, List.length_cons, List.length_flatMap, List.length_map,
      List.length_range]
    have hsum : ∀ L ≤ h, ((List.range L).map fun r ↦ cappedPow2 cap r).sum = 2 ^ L - 1 := by
      intro L hL
      induction L with
      | zero => simp
      | succ r ih =>
        have hcr : cappedPow2 cap r = 2 ^ r := by
          rw [cappedPow2_eq]
          exact min_eq_right ((Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega)).trans hcap)
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, ih (by omega), hcr, pow_succ, mul_two]
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
        omega
    rw [hsum h le_rfl]
    have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by norm_num)
    omega

lemma length_encodeLayerCtrlFromW {p : ℕ} (layer : List GateCode) :
    (encodeLayerCtrlFromW p (2 ^ p) layer).length = univStrideW (2 ^ p) := by
  have h1 : 2 ^ (p + 2) ≤ 4 * 2 ^ p := by rw [pow_add]; norm_num; ring_nf; rfl
  have h2 : 2 ^ p ≤ 4 * 2 ^ p := by omega
  simp only [encodeLayerCtrlFromW, List.length_append, List.length_flatMap,
    length_encodeRouteBitsFromW h1, length_encodeRouteBitsFromW h2,
    show ∀ g, (encodeGateFlags layer g).length = 4 from fun g ↦ by
      unfold encodeGateFlags; split_ifs <;> rfl,
    List.map_const', List.sum_replicate, smul_eq_mul, List.length_range, univStrideW, pow_add]
  ring

lemma length_encodeGridCircuitFromW (p D : ℕ) (C : LayeredCircuit) (x : List Bool) :
    (encodeGridCircuitFromW p (2 ^ p) D C x).length = univInputLenW (2 ^ p) D := by
  simp only [encodeGridCircuitFromW, List.length_append, List.length_map, List.length_flatMap,
    length_encodeLayerCtrlFromW, List.map_const', List.sum_replicate, smul_eq_mul,
    List.length_range, univInputLenW]

/-! ### Part 3: Polynomial-Time Computability of Both Builder and Encoder -/

lemma computableInPolyTime_routeTreeLevelFromW {α : Type} {enc : α ↪ List Bool}
    {cap h leafBase step ctrlBase r : α → ℕ}
    (hcap : ComputableInPolyTime cap enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary)
    (hleaf : ComputableInPolyTime leafBase enc encUnary)
    (hstep : ComputableInPolyTime step enc encUnary)
    (hctrl : ComputableInPolyTime ctrlBase enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime
      (fun a ↦ routeTreeLevelFromW (cap a) (h a) (leafBase a) (step a) (ctrlBase a) (r a))
      enc (encList (encList encGateCode)) := by
  unfold routeTreeLevelFromW
  have hs : ComputableInPolyTime (fun a ↦ cappedPow2 (cap a) (h a - 1 - r a)) enc encUnary := by
    fun_prop
  have hn : ComputableInPolyTime (fun a ↦ cappedPow2 (cap a) (r a)) enc encUnary := by
    fun_prop
  fun_prop

theorem computableInPolyTime_universalLayeredSimFromW :
    ComputableInPolyTime (fun x : ℕ × ℕ × ℕ ↦ universalLayeredSimFromW x.1 x.2.1 x.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encLayeredCircuit := by
  open scoped LayeredCircuit in
  have hw : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ ↦ univWidthW x.2.1 x.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by
    unfold univWidthW univInputLenW univStrideW; fun_prop
  have hrowAct : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ univRowActiveLayers q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair encUnary (encPair encUnary encUnary)) encUnary)
      (encList (encList encGateCode)) := by
    unfold univRowActiveLayers
    let encQ := encPair (encPair encUnary (encPair encUnary encUnary)) encUnary
    let encQS := encPair encQ encUnary
    let encQSI := encPair encQS encUnary
    have hcs : ComputableInPolyTime
        (fun z : (((ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
          cswapLayers (univRowCtrlW z.1.1.1.2.1 z.1.1.2 z.2) z.2
            (univGridWireW z.1.1.1.2.1 z.1.1.1.2.2 z.2 0))
        encQSI (encList (encList encGateCode)) := by
      refine computableInPolyTime_cswapLayers ?_ (by fun_prop) ?_
      · unfold univRowCtrlW univLayerCtrlW univStrideW; fun_prop
      · unfold univGridWireW univInputLenW univStrideW; fun_prop
    have hget : ComputableInPolyTime
        (fun z : (((ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
          (cswapLayers (univRowCtrlW z.1.1.1.2.1 z.1.1.2 z.2) z.2
            (univGridWireW z.1.1.1.2.1 z.1.1.1.2.2 z.2 0)).getD z.1.2 [])
        encQSI (encList encGateCode) :=
      ComputableInPolyTime.listGetDWithInput hcs (by fun_prop) []
    have hinner : ComputableInPolyTime
        (fun z : ((ℕ × ℕ × ℕ) × ℕ) × ℕ ↦
          (List.range z.1.1.2.1).flatMap fun i ↦
            (cswapLayers (univRowCtrlW z.1.1.2.1 z.1.2 i) i
              (univGridWireW z.1.1.2.1 z.1.1.2.2 i 0)).getD z.2 [])
        encQS (encList encGateCode) :=
      ComputableInPolyTime.flatMapWithInput (by fun_prop) hget
    exact ComputableInPolyTime.mapWith hinner (by fun_prop) (by fun_prop)
  have hrowTree : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ univRowTreeLayers q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair encUnary (encPair encUnary encUnary)) encUnary)
      (encList (encList encGateCode)) := by
    unfold univRowTreeLayers
    have hlvl := computableInPolyTime_routeTreeLevelFromW
      (enc := encPair (encPair (encPair (encPair (encPair encUnary (encPair encUnary encUnary))
        encUnary) encUnary) encUnary) encUnary)
      (cap := fun z ↦ 4 * z.1.1.1.1.2.1)
      (h := fun z ↦ z.1.1.1.1.1 + 2)
      (leafBase := fun z ↦ univGridWireW z.1.1.1.1.2.1 z.1.1.1.1.2.2 z.2 0)
      (step := fun _ ↦ 1)
      (ctrlBase := fun z ↦ univRowCtrlW z.1.1.1.1.2.1 z.1.1.1.2 z.2 + 1)
      (r := fun z ↦ z.1.1.2)
      (by fun_prop) (by fun_prop)
      (by unfold univGridWireW univInputLenW univStrideW; fun_prop)
      (by fun_prop)
      (by unfold univRowCtrlW univLayerCtrlW univStrideW; fun_prop)
      (by fun_prop)
    have hget : ComputableInPolyTime
        (fun z : ((((ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦
          (routeTreeLevelFromW (4 * z.1.1.1.1.2.1) (z.1.1.1.1.1 + 2)
            (univGridWireW z.1.1.1.1.2.1 z.1.1.1.1.2.2 z.2 0) 1
            (univRowCtrlW z.1.1.1.1.2.1 z.1.1.1.2 z.2 + 1) z.1.1.2).getD z.1.2 [])
        (encPair (encPair (encPair (encPair (encPair encUnary (encPair encUnary encUnary))
          encUnary) encUnary) encUnary) encUnary)
        (encList encGateCode) :=
      ComputableInPolyTime.listGetDWithInput hlvl (by fun_prop) []
    have hinner : ComputableInPolyTime
        (fun z : (((ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
          (List.range z.1.1.1.2.1).flatMap fun i ↦
            (routeTreeLevelFromW (4 * z.1.1.1.2.1) (z.1.1.1.1 + 2)
              (univGridWireW z.1.1.1.2.1 z.1.1.1.2.2 i 0) 1
              (univRowCtrlW z.1.1.1.2.1 z.1.1.2 i + 1) z.1.2).getD z.2 [])
        (encPair (encPair (encPair (encPair encUnary (encPair encUnary encUnary))
          encUnary) encUnary) encUnary)
        (encList encGateCode) :=
      ComputableInPolyTime.flatMapWithInput (by fun_prop) hget
    have hmid : ComputableInPolyTime
        (fun z : ((ℕ × ℕ × ℕ) × ℕ) × ℕ ↦
          (List.range 3).map fun s ↦
            (List.range z.1.1.2.1).flatMap fun i ↦
              (routeTreeLevelFromW (4 * z.1.1.2.1) (z.1.1.1 + 2)
                (univGridWireW z.1.1.2.1 z.1.1.2.2 i 0) 1
                (univRowCtrlW z.1.1.2.1 z.1.2 i + 1) z.2).getD s [])
        (encPair (encPair (encPair encUnary (encPair encUnary encUnary)) encUnary) encUnary)
        (encList (encList encGateCode)) :=
      ComputableInPolyTime.mapWith hinner (by fun_prop) (by fun_prop)
    exact ComputableInPolyTime.flatMapWithInput (by fun_prop) hmid
  have hcolTree : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ univColTreeLayers q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair encUnary (encPair encUnary encUnary)) encUnary)
      (encList (encList encGateCode)) := by
    unfold univColTreeLayers
    have hlvl := computableInPolyTime_routeTreeLevelFromW
      (enc := encPair (encPair (encPair (encPair (encPair encUnary (encPair encUnary encUnary))
        encUnary) encUnary) encUnary) encUnary)
      (cap := fun z ↦ 4 * z.1.1.1.1.2.1)
      (h := fun z ↦ z.1.1.1.1.1)
      (leafBase := fun z ↦ univGridWireW z.1.1.1.1.2.1 z.1.1.1.1.2.2 0 z.2)
      (step := fun z ↦ 4 * z.1.1.1.1.2.1)
      (ctrlBase := fun z ↦ univColCtrlW z.1.1.1.1.2.1 z.1.1.1.2 z.2 + 1)
      (r := fun z ↦ z.1.1.2)
      (by fun_prop) (by fun_prop)
      (by unfold univGridWireW univInputLenW univStrideW; fun_prop)
      (by fun_prop)
      (by unfold univColCtrlW univLayerCtrlW univStrideW; fun_prop)
      (by fun_prop)
    have hget : ComputableInPolyTime
        (fun z : ((((ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦
          (routeTreeLevelFromW (4 * z.1.1.1.1.2.1) z.1.1.1.1.1
            (univGridWireW z.1.1.1.1.2.1 z.1.1.1.1.2.2 0 z.2) (4 * z.1.1.1.1.2.1)
            (univColCtrlW z.1.1.1.1.2.1 z.1.1.1.2 z.2 + 1) z.1.1.2).getD z.1.2 [])
        (encPair (encPair (encPair (encPair (encPair encUnary (encPair encUnary encUnary))
          encUnary) encUnary) encUnary) encUnary)
        (encList encGateCode) :=
      ComputableInPolyTime.listGetDWithInput hlvl (by fun_prop) []
    have hinner : ComputableInPolyTime
        (fun z : (((ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
          (List.range (4 * z.1.1.1.2.1)).flatMap fun k ↦
            (routeTreeLevelFromW (4 * z.1.1.1.2.1) z.1.1.1.1
              (univGridWireW z.1.1.1.2.1 z.1.1.1.2.2 0 k) (4 * z.1.1.1.2.1)
              (univColCtrlW z.1.1.1.2.1 z.1.1.2 k + 1) z.1.2).getD z.2 [])
        (encPair (encPair (encPair (encPair encUnary (encPair encUnary encUnary))
          encUnary) encUnary) encUnary)
        (encList encGateCode) :=
      ComputableInPolyTime.flatMapWithInput (by fun_prop) hget
    have hmid : ComputableInPolyTime
        (fun z : ((ℕ × ℕ × ℕ) × ℕ) × ℕ ↦
          (List.range 3).map fun s ↦
            (List.range (4 * z.1.1.2.1)).flatMap fun k ↦
              (routeTreeLevelFromW (4 * z.1.1.2.1) z.1.1.1
                (univGridWireW z.1.1.2.1 z.1.1.2.2 0 k) (4 * z.1.1.2.1)
                (univColCtrlW z.1.1.2.1 z.1.2 k + 1) z.2).getD s [])
        (encPair (encPair (encPair encUnary (encPair encUnary encUnary)) encUnary) encUnary)
        (encList (encList encGateCode)) :=
      ComputableInPolyTime.mapWith hinner (by fun_prop) (by fun_prop)
    have hfwd : ComputableInPolyTime
        (fun q : (ℕ × ℕ × ℕ) × ℕ ↦
          (List.range q.1.1).flatMap fun r ↦
            (List.range 3).map fun s ↦
              (List.range (4 * q.1.2.1)).flatMap fun k ↦
                (routeTreeLevelFromW (4 * q.1.2.1) q.1.1
                  (univGridWireW q.1.2.1 q.1.2.2 0 k) (4 * q.1.2.1)
                  (univColCtrlW q.1.2.1 q.2 k + 1) r).getD s [])
        (encPair (encPair encUnary (encPair encUnary encUnary)) encUnary)
        (encList (encList encGateCode)) :=
      ComputableInPolyTime.flatMapWithInput (by fun_prop) hmid
    have hrev : ComputableInPolyTime
        (fun L : List (List GateCode) ↦ L.reverse.map List.reverse)
        (encList (encList encGateCode)) (encList (encList encGateCode)) := by fun_prop
    exact hrev.comp hfwd
  have hcolAct : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ univColActiveLayers q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair encUnary (encPair encUnary encUnary)) encUnary)
      (encList (encList encGateCode)) := by
    unfold univColActiveLayers
    let encQ := encPair (encPair encUnary (encPair encUnary encUnary)) encUnary
    let encQS := encPair encQ encUnary
    let encQSK := encPair encQS encUnary
    have hcs : ComputableInPolyTime
        (fun z : (((ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
          cswapLayers (univColCtrlW z.1.1.1.2.1 z.1.1.2 z.2)
            (univPortWireW z.1.1.1.2.1 z.1.1.1.2.2 z.2)
            (univGridWireW z.1.1.1.2.1 z.1.1.1.2.2 0 z.2))
        encQSK (encList (encList encGateCode)) := by
      refine computableInPolyTime_cswapLayers ?_ ?_ ?_
      · unfold univColCtrlW univLayerCtrlW univStrideW; fun_prop
      · unfold univPortWireW univInputLenW univStrideW; fun_prop
      · unfold univGridWireW univInputLenW univStrideW; fun_prop
    have hget : ComputableInPolyTime
        (fun z : (((ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
          (cswapLayers (univColCtrlW z.1.1.1.2.1 z.1.1.2 z.2)
            (univPortWireW z.1.1.1.2.1 z.1.1.1.2.2 z.2)
            (univGridWireW z.1.1.1.2.1 z.1.1.1.2.2 0 z.2)).getD z.1.2 [])
        encQSK (encList encGateCode) :=
      ComputableInPolyTime.listGetDWithInput hcs (by fun_prop) []
    have hinner : ComputableInPolyTime
        (fun z : ((ℕ × ℕ × ℕ) × ℕ) × ℕ ↦
          (List.range (4 * z.1.1.2.1)).flatMap fun k ↦
            (cswapLayers (univColCtrlW z.1.1.2.1 z.1.2 k)
              (univPortWireW z.1.1.2.1 z.1.1.2.2 k)
              (univGridWireW z.1.1.2.1 z.1.1.2.2 0 k)).getD z.2 [])
        encQS (encList encGateCode) :=
      ComputableInPolyTime.flatMapWithInput (by fun_prop) hget
    exact ComputableInPolyTime.mapWith hinner (by fun_prop) (by fun_prop)
  have hexec : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ univExecLayers q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair encUnary (encPair encUnary encUnary)) encUnary)
      (encList (encList encGateCode)) := by
    unfold univExecLayers
    let encQ := encPair (encPair encUnary (encPair encUnary encUnary)) encUnary
    let encQS := encPair encQ encUnary
    let encQSG := encPair encQS encUnary
    have hslot : ComputableInPolyTime
        (fun z : (((ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
          execSlotLayers
            (univPortWireW z.1.1.1.2.1 z.1.1.1.2.2 (3 * z.2))
            (univPortWireW z.1.1.1.2.1 z.1.1.1.2.2 (3 * z.2 + 1))
            (univPortWireW z.1.1.1.2.1 z.1.1.1.2.2 (3 * z.2 + 2))
            (univGateCtrlW z.1.1.1.2.1 z.1.1.2 z.2)
            (univGateCtrlW z.1.1.1.2.1 z.1.1.2 z.2 + 1)
            (univGateCtrlW z.1.1.1.2.1 z.1.1.2 z.2 + 2)
            (univGateCtrlW z.1.1.1.2.1 z.1.1.2 z.2 + 3)
            (univTmpWireW z.1.1.1.2.1 z.1.1.1.2.2 z.2)
            (univHAncWireW z.1.1.1.2.1 z.1.1.1.2.2 z.1.1.2 z.2))
        encQSG (encList (encList encGateCode)) := by
      refine computableInPolyTime_execSlotLayers ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (simp only [univPortWireW, univGateCtrlW, univLayerCtrlW, univTmpWireW, univHAncWireW,
          univInputLenW, univStrideW]; fun_prop)
    have hget : ComputableInPolyTime
        (fun z : (((ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
          (execSlotLayers
            (univPortWireW z.1.1.1.2.1 z.1.1.1.2.2 (3 * z.2))
            (univPortWireW z.1.1.1.2.1 z.1.1.1.2.2 (3 * z.2 + 1))
            (univPortWireW z.1.1.1.2.1 z.1.1.1.2.2 (3 * z.2 + 2))
            (univGateCtrlW z.1.1.1.2.1 z.1.1.2 z.2)
            (univGateCtrlW z.1.1.1.2.1 z.1.1.2 z.2 + 1)
            (univGateCtrlW z.1.1.1.2.1 z.1.1.2 z.2 + 2)
            (univGateCtrlW z.1.1.1.2.1 z.1.1.2 z.2 + 3)
            (univTmpWireW z.1.1.1.2.1 z.1.1.1.2.2 z.2)
            (univHAncWireW z.1.1.1.2.1 z.1.1.1.2.2 z.1.1.2 z.2)).getD z.1.2 [])
        encQSG (encList encGateCode) :=
      ComputableInPolyTime.listGetDWithInput hslot (by fun_prop) []
    have hinner : ComputableInPolyTime
        (fun z : ((ℕ × ℕ × ℕ) × ℕ) × ℕ ↦
          (List.range z.1.1.2.1).flatMap fun g ↦
            (execSlotLayers
              (univPortWireW z.1.1.2.1 z.1.1.2.2 (3 * g))
              (univPortWireW z.1.1.2.1 z.1.1.2.2 (3 * g + 1))
              (univPortWireW z.1.1.2.1 z.1.1.2.2 (3 * g + 2))
              (univGateCtrlW z.1.1.2.1 z.1.2 g)
              (univGateCtrlW z.1.1.2.1 z.1.2 g + 1)
              (univGateCtrlW z.1.1.2.1 z.1.2 g + 2)
              (univGateCtrlW z.1.1.2.1 z.1.2 g + 3)
              (univTmpWireW z.1.1.2.1 z.1.1.2.2 g)
              (univHAncWireW z.1.1.2.1 z.1.1.2.2 z.1.2 g)).getD z.2 [])
        encQS (encList encGateCode) :=
      ComputableInPolyTime.flatMapWithInput (by fun_prop) hget
    exact ComputableInPolyTime.mapWith hinner (by fun_prop) (by fun_prop)
  have hmacro : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ univMacroLayer q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair encUnary (encPair encUnary encUnary)) encUnary)
      (encList (encList encGateCode)) := by
    have hrt : ComputableInPolyTime
        (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ univRouteLayers q.1.1 q.1.2.1 q.1.2.2 q.2)
        (encPair (encPair encUnary (encPair encUnary encUnary)) encUnary)
        (encList (encList encGateCode)) := by
      unfold univRouteLayers
      exact ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend' hrowAct hrowTree) hcolTree) hcolAct
    have hrev : ComputableInPolyTime
        (fun L : List (List GateCode) ↦ L.reverse.map List.reverse)
        (encList (encList encGateCode)) (encList (encList encGateCode)) := by fun_prop
    unfold univMacroLayer
    exact ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hrt hexec) (hrev.comp hrt)
  have hlayers : ComputableInPolyTime
      (fun x : ℕ × ℕ × ℕ ↦ (List.range x.2.2).flatMap (univMacroLayer x.1 x.2.1 x.2.2))
      (encPair encUnary (encPair encUnary encUnary)) (encList (encList encGateCode)) :=
    ComputableInPolyTime.flatMapWithInput (by fun_prop) hmacro
  exact (hw.prod hlayers).of_enc_eq fun _ ↦ rfl

private lemma computableInPolyTime_wireOfPort :
    ComputableInPolyTime (fun p : List GateCode × ℕ ↦ wireOfPort p.1 p.2)
      (encPair (encList encGateCode) encUnary) (encOption encUnary) := by
  let encP := encPair (encList encGateCode) encUnary
  have hws : ComputableInPolyTime
      (fun p : List GateCode × ℕ ↦ gateCodeWires (p.1.getD (p.2 / 3) (false, 0, [])))
      encP (encList encUnary) := by
    have hg : ComputableInPolyTime
        (fun p : List GateCode × ℕ ↦ p.1.getD (p.2 / 3) (false, 0, []))
        encP encGateCode := by fun_prop
    have hgw : ComputableInPolyTime gateCodeWires encGateCode (encList encUnary) := by
      have : gateCodeWires = fun g : GateCode ↦ g.2.1 :: g.2.2 := funext gateCodeWires_eq
      rw [this]; fun_prop
    exact hgw.comp hg
  have hinner : ComputableInPolyTime
      (fun p : List GateCode × ℕ ↦
        if p.2 % 3 < (gateCodeWires (p.1.getD (p.2 / 3) (false, 0, []))).length then
          some ((gateCodeWires (p.1.getD (p.2 / 3) (false, 0, []))).getD (p.2 % 3) 0)
        else none)
      encP (encOption encUnary) := by
    have hcond : ComputableInPolyTime
        (fun p : List GateCode × ℕ ↦
          decide (p.2 % 3 < (gateCodeWires (p.1.getD (p.2 / 3) (false, 0, []))).length))
        encP encBool := by fun_prop
    have hthen : ComputableInPolyTime
        (fun p : List GateCode × ℕ ↦
          some ((gateCodeWires (p.1.getD (p.2 / 3) (false, 0, []))).getD (p.2 % 3) 0))
        encP (encOption encUnary) := by
      have hget : ComputableInPolyTime
          (fun p : List GateCode × ℕ ↦
            (gateCodeWires (p.1.getD (p.2 / 3) (false, 0, []))).getD (p.2 % 3) 0)
          encP encUnary := ComputableInPolyTime.listGetDWithInput hws (by fun_prop) 0
      exact (ComputableInPolyTime.optionSome encUnary).comp hget
    have helse : ComputableInPolyTime (fun _ : List GateCode × ℕ ↦ (none : Option ℕ))
        encP (encOption encUnary) := by fun_prop
    simpa using ComputableInPolyTime.ite' hcond hthen helse
  have hcond0 : ComputableInPolyTime
      (fun p : List GateCode × ℕ ↦ decide (p.2 / 3 < p.1.length)) encP encBool := by fun_prop
  have helse0 : ComputableInPolyTime (fun _ : List GateCode × ℕ ↦ (none : Option ℕ))
      encP (encOption encUnary) := by fun_prop
  have hcomb := ComputableInPolyTime.ite' hcond0 hinner helse0
  simpa [wireOfPort] using hcomb

private lemma computableInPolyTime_portOfWire :
    ComputableInPolyTime (fun p : (ℕ × List GateCode) × ℕ ↦ portOfWire p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encGateCode)) encUnary) (encOption encUnary) := by
  unfold portOfWire
  let encQ := encPair (encPair (encPair encUnary (encList encGateCode)) encUnary) encUnary
  have htest : ComputableInPolyTime
      (fun q : ((ℕ × List GateCode) × ℕ) × ℕ ↦ wireOfPort q.1.1.2 q.2 == some q.1.2)
      encQ encBool := by
    have harg : ComputableInPolyTime
        (fun q : ((ℕ × List GateCode) × ℕ) × ℕ ↦ (q.1.1.2, q.2))
        encQ (encPair (encList encGateCode) encUnary) := by fun_prop
    have hw1 : ComputableInPolyTime
        (fun q : ((ℕ × List GateCode) × ℕ) × ℕ ↦ wireOfPort q.1.1.2 q.2)
        encQ (encOption encUnary) := computableInPolyTime_wireOfPort.comp harg
    have hw2 : ComputableInPolyTime
        (fun q : ((ℕ × List GateCode) × ℕ) × ℕ ↦ some q.1.2)
        encQ (encOption encUnary) := by fun_prop
    exact ComputableInPolyTime.beq hw1 hw2
  exact ComputableInPolyTime.findWithInput (by fun_prop) htest

private lemma computableInPolyTime_encodeRouteBitsFromW :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × Option ℕ ↦ encodeRouteBitsFromW q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) (encOption encUnary)) (encList encBool) := by
  let encR := encPair (encPair encUnary encUnary) (encOption encUnary)
  have hnone : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × Option ℕ ↦ List.replicate (cappedPow2 q.1.1 q.1.2) false)
      encR (encList encBool) := by fun_prop
  have hsome : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × Option ℕ) × ℕ ↦
        true :: (List.range q.1.1.2).flatMap fun r ↦
          (List.range (cappedPow2 q.1.1.1 r)).map fun j ↦
            routeBitFromW q.1.1.1 q.1.1.2 q.2 r j)
      (encPair encR encUnary) (encList encBool) := by
    unfold routeBitFromW
    fun_prop
  have heq : ∀ q : (ℕ × ℕ) × Option ℕ,
      encodeRouteBitsFromW q.1.1 q.1.2 q.2 =
        if q.2.isSome then
          true :: (List.range q.1.2).flatMap fun r ↦
            (List.range (cappedPow2 q.1.1 r)).map fun j ↦
              routeBitFromW q.1.1 q.1.2 (q.2.getD 0) r j
        else List.replicate (cappedPow2 q.1.1 q.1.2) false := fun q ↦ by
    rcases q with ⟨⟨cap, h⟩, _ | target⟩ <;> rfl
  simp_rw [heq]
  have hget : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × Option ℕ ↦ q.2.getD 0) encR encUnary := by fun_prop
  have hsome' := hsome.comp (ComputableInPolyTime.id'.prod hget)
  exact ComputableInPolyTime.ite' (by fun_prop) hsome' hnone

private lemma computableInPolyTime_encodeGateFlags :
    ComputableInPolyTime (fun p : List GateCode × ℕ ↦ encodeGateFlags p.1 p.2)
      (encPair (encList encGateCode) encUnary) (encList encBool) := by
  unfold encodeGateFlags; fun_prop

private lemma computableInPolyTime_encodeLayerCtrlFromW :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List GateCode ↦ encodeLayerCtrlFromW q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) (encList encGateCode)) (encList encBool) := by
  let encLC := encPair (encPair encUnary encUnary) (encList encGateCode)
  let encLCN := encPair encLC encUnary
  have hpart1 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List GateCode ↦
        (List.range q.1.2).flatMap fun i ↦
          encodeRouteBitsFromW (4 * q.1.2) (q.1.1 + 2) (portOfWire q.1.2 q.2 i))
      encLC (encList encBool) := by
    have harg1 : ComputableInPolyTime
        (fun z : ((ℕ × ℕ) × List GateCode) × ℕ ↦ (4 * z.1.1.2, z.1.1.1 + 2))
        encLCN (encPair encUnary encUnary) := by fun_prop
    have harg2 : ComputableInPolyTime
        (fun z : ((ℕ × ℕ) × List GateCode) × ℕ ↦ ((z.1.1.2, z.1.2), z.2))
        encLCN (encPair (encPair encUnary (encList encGateCode)) encUnary) := by fun_prop
    have hstep : ComputableInPolyTime
        (fun z : ((ℕ × ℕ) × List GateCode) × ℕ ↦
          encodeRouteBitsFromW (4 * z.1.1.2) (z.1.1.1 + 2) (portOfWire z.1.1.2 z.1.2 z.2))
        encLCN (encList encBool) :=
      computableInPolyTime_encodeRouteBitsFromW.comp
        (harg1.prod (computableInPolyTime_portOfWire.comp harg2))
    exact ComputableInPolyTime.flatMapWithInput (by fun_prop) hstep
  have hpart2 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List GateCode ↦
        (List.range (4 * q.1.2)).flatMap fun k ↦
          encodeRouteBitsFromW (4 * q.1.2) q.1.1 (wireOfPort q.2 k))
      encLC (encList encBool) := by
    have harg1 : ComputableInPolyTime
        (fun z : ((ℕ × ℕ) × List GateCode) × ℕ ↦ (4 * z.1.1.2, z.1.1.1))
        encLCN (encPair encUnary encUnary) := by fun_prop
    have harg2 : ComputableInPolyTime
        (fun z : ((ℕ × ℕ) × List GateCode) × ℕ ↦ (z.1.2, z.2))
        encLCN (encPair (encList encGateCode) encUnary) := by fun_prop
    have hstep : ComputableInPolyTime
        (fun z : ((ℕ × ℕ) × List GateCode) × ℕ ↦
          encodeRouteBitsFromW (4 * z.1.1.2) z.1.1.1 (wireOfPort z.1.2 z.2))
        encLCN (encList encBool) :=
      computableInPolyTime_encodeRouteBitsFromW.comp
        (harg1.prod (computableInPolyTime_wireOfPort.comp harg2))
    exact ComputableInPolyTime.flatMapWithInput (by fun_prop) hstep
  have hpart3 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List GateCode ↦
        (List.range q.1.2).flatMap fun g ↦ encodeGateFlags q.2 g)
      encLC (encList encBool) := by
    have harg : ComputableInPolyTime
        (fun z : ((ℕ × ℕ) × List GateCode) × ℕ ↦ (z.1.2, z.2))
        encLCN (encPair (encList encGateCode) encUnary) := by fun_prop
    have hstep : ComputableInPolyTime
        (fun z : ((ℕ × ℕ) × List GateCode) × ℕ ↦ encodeGateFlags z.1.2 z.2)
        encLCN (encList encBool) := computableInPolyTime_encodeGateFlags.comp harg
    exact ComputableInPolyTime.flatMapWithInput (by fun_prop) hstep
  unfold encodeLayerCtrlFromW
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hpart1 hpart2) hpart3

private lemma computableInPolyTime_encodeGridCircuit_aux
    (f : (ℕ × ℕ) × List GateCode → List Bool)
    (hf : ComputableInPolyTime f
      (encPair (encPair encUnary encUnary) (encList encGateCode)) (encList encBool)) :
    ComputableInPolyTime
      (fun z : ((ℕ × ℕ × ℕ) × LayeredCircuit) × List Bool ↦
        ((List.range z.1.1.2.1).map fun i ↦ z.2.getD i false) ++
        ((List.range z.1.1.2.2).flatMap fun ℓ ↦ f ((z.1.1.1, z.1.1.2.1), z.1.2.layers.getD ℓ [])))
      (encPair (encPair (encPair encUnary (encPair encUnary encUnary)) encLayeredCircuit) encBits)
      encBits := by
  open scoped LayeredCircuit in
  let encT := encPair encUnary (encPair encUnary encUnary)
  let encTC := encPair encT encLayeredCircuit
  let encZ := encPair encTC encBits
  let encZN := encPair encZ encUnary
  have hZ_TC : ComputableInPolyTime (fun z : ((ℕ × ℕ × ℕ) × LayeredCircuit) × List Bool ↦ z.1)
      encZ encTC := ComputableInPolyTime.id'.fst'
  have hZ_T : ComputableInPolyTime (fun z : ((ℕ × ℕ × ℕ) × LayeredCircuit) × List Bool ↦ z.1.1)
      encZ encT := hZ_TC.fst'
  have hZ_W : ComputableInPolyTime
      (fun z : ((ℕ × ℕ × ℕ) × LayeredCircuit) × List Bool ↦ z.1.1.2.1) encZ encUnary :=
    hZ_T.snd'.fst'
  have hZ_D : ComputableInPolyTime
      (fun z : ((ℕ × ℕ × ℕ) × LayeredCircuit) × List Bool ↦ z.1.1.2.2) encZ encUnary :=
    hZ_T.snd'.snd'
  have hW_Z : ComputableInPolyTime
      (fun w : (((ℕ × ℕ × ℕ) × LayeredCircuit) × List Bool) × ℕ ↦ w.1) encZN encZ :=
    ComputableInPolyTime.id'.fst'
  have hW_idx : ComputableInPolyTime
      (fun w : (((ℕ × ℕ × ℕ) × LayeredCircuit) × List Bool) × ℕ ↦ w.2) encZN encUnary :=
    ComputableInPolyTime.id'.snd'
  have hp1 : ComputableInPolyTime
      (fun z : ((ℕ × ℕ × ℕ) × LayeredCircuit) × List Bool ↦
        (List.range z.1.1.2.1).map fun i ↦ z.2.getD i false)
      encZ (encList encBool) := by
    have hbits : ComputableInPolyTime
        (fun w : (((ℕ × ℕ × ℕ) × LayeredCircuit) × List Bool) × ℕ ↦ w.1.2)
        encZN (encList encBool) :=
      (bits_encList_polyTime encBool).1.comp hW_Z.snd'
    have hget : ComputableInPolyTime
        (fun w : (((ℕ × ℕ × ℕ) × LayeredCircuit) × List Bool) × ℕ ↦ w.1.2.getD w.2 false)
        encZN encBool :=
      ComputableInPolyTime.listGetDWithInput hbits hW_idx false
    exact ComputableInPolyTime.mapWith hget ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hZ_W)
  have hp2 : ComputableInPolyTime
      (fun z : ((ℕ × ℕ × ℕ) × LayeredCircuit) × List Bool ↦
        (List.range z.1.1.2.2).flatMap fun ℓ ↦ f ((z.1.1.1, z.1.1.2.1), z.1.2.layers.getD ℓ []))
      encZ (encList encBool) := by
    have harg1 : ComputableInPolyTime
        (fun w : (((ℕ × ℕ × ℕ) × LayeredCircuit) × List Bool) × ℕ ↦
          (w.1.1.1.1, w.1.1.1.2.1))
        encZN (encPair encUnary encUnary) :=
      hW_Z.fst'.fst'.fst'.prod hW_Z.fst'.fst'.snd'.fst'
    have hClayers : ComputableInPolyTime LayeredCircuit.layers encLayeredCircuit
        (encList (encList encGateCode)) := by fun_prop
    have hls : ComputableInPolyTime
        (fun w : (((ℕ × ℕ × ℕ) × LayeredCircuit) × List Bool) × ℕ ↦
          w.1.1.2.layers.getD w.2 [])
        encZN (encList encGateCode) :=
      ComputableInPolyTime.listGetDWithInput (hClayers.comp hW_Z.fst'.snd') hW_idx []
    have hstep : ComputableInPolyTime
        (fun w : (((ℕ × ℕ × ℕ) × LayeredCircuit) × List Bool) × ℕ ↦
          f ((w.1.1.1.1, w.1.1.1.2.1), w.1.1.2.layers.getD w.2 []))
        encZN (encList encBool) := hf.comp (harg1.prod hls)
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hZ_D) hstep
  exact (bits_encList_polyTime encBool).2.comp (ComputableInPolyTime.listAppend' hp1 hp2)

theorem computableInPolyTime_encodeGridCircuitFromW :
    ComputableInPolyTime
      (fun z : ((ℕ × ℕ × ℕ) × LayeredCircuit) × List Bool ↦
        encodeGridCircuitFromW z.1.1.1 z.1.1.2.1 z.1.1.2.2 z.1.2 z.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encUnary)) encLayeredCircuit) encBits)
      encBits :=
  computableInPolyTime_encodeGridCircuit_aux
    (fun q : (ℕ × ℕ) × List GateCode ↦ encodeLayerCtrlFromW q.1.1 q.1.2 q.2)
    computableInPolyTime_encodeLayerCtrlFromW

/-! ### Part 4: Wire-Port Bijection, Control-Bit Readout, and Well-Formedness -/

lemma gateCodeWires_length_pos (g : GateCode) : 0 < (gateCodeWires g).length := by
  rw [gateCodeWires_eq]; simp

lemma gateCodeWires_length_le_three {W : ℕ} {g : GateCode} (hg : g.WellFormed W) :
    (gateCodeWires g).length ≤ 3 := by
  rcases g with ⟨b, t, cs⟩
  rw [gateCodeWires_eq]
  cases b
  · have hcs : cs.length ≤ 2 := hg.1
    simp; omega
  · have hcs : cs = [] := hg.2
    simp [hcs]

lemma mem_gateCodeWires_lt {W : ℕ} {g : GateCode} (hg : g.WellFormed W) {w : ℕ}
    (hw : w ∈ gateCodeWires g) : w < W := by
  rcases g with ⟨b, t, cs⟩
  rw [gateCodeWires_eq] at hw
  cases b
  · exact hg.2.2 w hw
  · rw [hg.2] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; exact hg.1

lemma length_le_width_of_wellFormedGateLayer {W : ℕ} {layer : List GateCode}
    (hl : WellFormedGateLayer W layer) : layer.length ≤ W := by
  rw [wellFormedGateLayer_iff] at hl
  have hlen_le : layer.length ≤ (layer.flatMap gateCodeWires).length := by
    rw [List.length_flatMap]
    calc layer.length = (layer.map fun _ ↦ 1).sum := by simp
      _ ≤ (layer.map fun g ↦ (gateCodeWires g).length).sum := by
        clear hl
        induction layer with
        | nil => simp
        | cons g gs ih =>
          simp only [List.map_cons, List.sum_cons]
          have := gateCodeWires_length_pos g
          omega
  have hsub : (layer.flatMap gateCodeWires).toFinset ⊆ Finset.range W := by
    intro w hw
    rw [List.mem_toFinset, List.mem_flatMap] at hw
    obtain ⟨g, hg, hwg⟩ := hw
    exact Finset.mem_range.mpr (mem_gateCodeWires_lt (hl.1 g hg) hwg)
  have hcard : (layer.flatMap gateCodeWires).length ≤ W := by
    rw [← List.toFinset_card_of_nodup hl.2]
    exact (Finset.card_le_card hsub).trans (by simp)
  omega

lemma wireOfPort_eq_some_iff {W : ℕ} {layer : List GateCode}
    (_hl : WellFormedGateLayer W layer) {k i : ℕ} :
    wireOfPort layer k = some i ↔
      ∃ (hidx : k / 3 < layer.length) (hq : k % 3 < (gateCodeWires (layer[k / 3]'hidx)).length),
        (gateCodeWires (layer[k / 3]'hidx))[k % 3]'hq = i := by
  unfold wireOfPort
  constructor
  · intro h
    dsimp only at h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq] at h
      have hget : layer.getD (k / 3) (false, 0, []) = layer[k / 3]'h1 :=
        List.getD_eq_getElem _ _ h1
      rw [hget] at h2 h
      refine ⟨h1, h2, ?_⟩
      rwa [List.getD_eq_getElem _ _ h2] at h
  · rintro ⟨h1, h2, rfl⟩
    have hget : layer.getD (k / 3) (false, 0, []) = layer[k / 3]'h1 :=
      List.getD_eq_getElem _ _ h1
    simp only [h1, ↓reduceIte, hget, h2, List.getD_eq_getElem _ _ h2]

lemma wireOfPort_lt_of_eq_some {W : ℕ} {layer : List GateCode}
    (hl : WellFormedGateLayer W layer) {k i : ℕ} (h : wireOfPort layer k = some i) :
    k < 3 * W ∧ i < W := by
  obtain ⟨hidx, hq, hi⟩ := (wireOfPort_eq_some_iff hl).mp h
  have hlen := length_le_width_of_wellFormedGateLayer hl
  have hk : k < 3 * W := by omega
  rw [wellFormedGateLayer_iff] at hl
  have hmem : i ∈ gateCodeWires (layer[k / 3]'hidx) := hi ▸ List.getElem_mem hq
  exact ⟨hk, mem_gateCodeWires_lt (hl.1 _ (List.getElem_mem hidx)) hmem⟩

private lemma nodup_flatMap_index_eq {α β : Type*} {l : List α} {f : α → List β}
    (hnd : (l.flatMap f).Nodup) {i₁ i₂ j₁ j₂ : ℕ}
    (hi₁ : i₁ < l.length) (hi₂ : i₂ < l.length)
    (hj₁ : j₁ < (f (l[i₁]'hi₁)).length) (hj₂ : j₂ < (f (l[i₂]'hi₂)).length)
    (heq : (f (l[i₁]'hi₁))[j₁]'hj₁ = (f (l[i₂]'hi₂))[j₂]'hj₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  induction l generalizing i₁ i₂ with
  | nil => simp at hi₁
  | cons a l ih =>
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    rcases hnd with ⟨hnda, hndl, hdisj⟩
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        refine ⟨rfl, ?_⟩
        simp only [List.getElem_cons_zero] at heq
        exact (List.Nodup.getElem_inj_iff hnda).mp heq
      | succ i₂' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have h1 : (f a)[j₁]'hj₁ ∈ f a := List.getElem_mem hj₁
        have h2 : (f (l[i₂']'(Nat.lt_of_succ_lt_succ hi₂)))[j₂]'hj₂ ∈ l.flatMap f :=
          List.mem_flatMap.mpr ⟨l[i₂']'(Nat.lt_of_succ_lt_succ hi₂),
            List.getElem_mem _, List.getElem_mem hj₂⟩
        exact absurd heq (hdisj _ h1 _ h2)
    | succ i₁' =>
      cases i₂ with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have h1 : (f a)[j₂]'hj₂ ∈ f a := List.getElem_mem hj₂
        have h2 : (f (l[i₁']'(Nat.lt_of_succ_lt_succ hi₁)))[j₁]'hj₁ ∈ l.flatMap f :=
          List.mem_flatMap.mpr ⟨l[i₁']'(Nat.lt_of_succ_lt_succ hi₁),
            List.getElem_mem _, List.getElem_mem hj₁⟩
        exact absurd heq.symm (hdisj _ h1 _ h2)
      | succ i₂' =>
        simp only [List.getElem_cons_succ] at heq
        obtain ⟨hi, hj⟩ := ih hndl (Nat.lt_of_succ_lt_succ hi₁) (Nat.lt_of_succ_lt_succ hi₂)
          hj₁ hj₂ heq
        exact ⟨congrArg Nat.succ hi, hj⟩

lemma wireOfPort_inj {W : ℕ} {layer : List GateCode} (hl : WellFormedGateLayer W layer)
    {k₁ k₂ i : ℕ} (h₁ : wireOfPort layer k₁ = some i) (h₂ : wireOfPort layer k₂ = some i) :
    k₁ = k₂ := by
  obtain ⟨hidx₁, hq₁, heq₁⟩ := (wireOfPort_eq_some_iff hl).mp h₁
  obtain ⟨hidx₂, hq₂, heq₂⟩ := (wireOfPort_eq_some_iff hl).mp h₂
  rw [wellFormedGateLayer_iff] at hl
  obtain ⟨hdiv, hmod⟩ := nodup_flatMap_index_eq hl.2 hidx₁ hidx₂ hq₁ hq₂ (heq₁.trans heq₂.symm)
  omega

lemma portOfWire_eq_some_iff {W : ℕ} {layer : List GateCode} (hl : WellFormedGateLayer W layer)
    {i k : ℕ} : portOfWire W layer i = some k ↔ wireOfPort layer k = some i := by
  unfold portOfWire
  constructor
  · intro h
    have hmem := List.mem_of_find?_eq_some h
    have hpred := List.find?_some h
    simpa using hpred
  · intro h
    have hk := (wireOfPort_lt_of_eq_some hl h).1
    rcases hfind : (List.range (3 * W)).find? (fun k' ↦ wireOfPort layer k' == some i) with
        _ | k'
    · exfalso
      have hnone := List.find?_eq_none.mp hfind k (List.mem_range.mpr hk)
      simp [h] at hnone
    · have hpred : wireOfPort layer k' = some i := by simpa using List.find?_some hfind
      rw [wireOfPort_inj hl hpred h]

lemma portOfWire_eq_none_iff {W : ℕ} {layer : List GateCode} (hl : WellFormedGateLayer W layer)
    {i : ℕ} : portOfWire W layer i = none ↔ ∀ k, wireOfPort layer k ≠ some i := by
  constructor
  · intro h k hk
    have := (portOfWire_eq_some_iff hl).mpr hk
    rw [h] at this; cases this
  · intro h
    cases hp : portOfWire W layer i with
    | none => rfl
    | some k => exact absurd ((portOfWire_eq_some_iff hl).mp hp) (h k)

/-! #### Control-Bit Readout Lemmas -/

private lemma getD_append_left {α : Type*} (l₁ l₂ : List α) {i : ℕ} (hi : i < l₁.length) (d : α) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi,
    List.getElem_append_left hi]

private lemma getD_append_right {α : Type*} (l₁ l₂ : List α) {i : ℕ} (hi : l₁.length ≤ i)
    (d : α) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  by_cases h2 : i - l₁.length < l₂.length
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h2,
      List.getElem_append_right hi]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private lemma getD_flatMap_const_length {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hlen : ∀ a ∈ l, (f a).length = k) {i j : ℕ} (hi : i < l.length) (hj : j < k) (d : β) :
    (l.flatMap f).getD (i * k + j) d = (f (l[i]'hi)).getD j d := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.flatMap_cons]
    have ha : (f a).length = k := hlen a (List.mem_cons_self ..)
    cases i with
    | zero =>
      simp only [zero_mul, zero_add, List.getElem_cons_zero]
      exact getD_append_left (f a) (l.flatMap f) (by omega) d
    | succ i' =>
      simp only [List.getElem_cons_succ]
      rw [getD_append_right (f a) (l.flatMap f) (by rw [ha, Nat.succ_mul]; omega) d]
      have hidx : (i' + 1) * k + j - (f a).length = i' * k + j := by
        rw [ha, Nat.succ_mul]; omega
      rw [hidx]
      exact ih (fun b hb ↦ hlen b (List.mem_cons_of_mem _ hb)) (Nat.lt_of_succ_lt_succ hi)

lemma getD_encodeRouteBitsFromW_zero {cap h : ℕ} (hcap : 2 ^ h ≤ cap) (opt : Option ℕ) :
    (encodeRouteBitsFromW cap h opt).getD 0 false = opt.isSome := by
  cases opt with
  | none =>
    have hpos : 0 < 2 ^ h := pow_pos (by norm_num) h
    have hc : cappedPow2 cap h = 2 ^ h := by rw [cappedPow2_eq]; exact min_eq_right hcap
    simp only [encodeRouteBitsFromW, hc, Option.isSome_none]
    rw [List.getD_eq_getElem _ _ (by simp [hpos])]
    simp
  | some k => simp [encodeRouteBitsFromW]

lemma getD_encodeRouteBitsFromW_tree {cap h : ℕ} (hcap : 2 ^ h ≤ cap) (opt : Option ℕ)
    {r j : ℕ} (hr : r < h) (hj : j < 2 ^ r) :
    (encodeRouteBitsFromW cap h opt).getD (1 + (2 ^ r - 1 + j)) false =
      match opt with
      | none => false
      | some k => routeBit h k r j := by
  cases opt with
  | none =>
    have hlt : 1 + (2 ^ r - 1 + j) < 2 ^ h := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (r + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ, mul_two] at h2; omega
    have hc : cappedPow2 cap h = 2 ^ h := by rw [cappedPow2_eq]; exact min_eq_right hcap
    simp only [encodeRouteBitsFromW, hc]
    rw [List.getD_eq_getElem _ _ (by simp [hlt])]
    simp
  | some k =>
    simp only [encodeRouteBitsFromW, Nat.add_comm 1, List.getD_cons_succ]
    have hsplit : List.range h =
        List.range r ++ [r] ++ (List.range (h - r - 1)).map (· + (r + 1)) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi₁ hi₂
        simp only [List.length_range] at hi₁
        rw [List.getElem_range]
        by_cases h1 : i < r + 1
        · rw [List.getElem_append_left (by simp; omega)]
          by_cases h2 : i < r
          · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
          · rw [List.getElem_append_right (by simp; omega)]
            simp; omega
        · rw [List.getElem_append_right (by simp; omega)]
          simp; omega
    have hlen_pre : ((List.range r).flatMap fun r' ↦
        (List.range (cappedPow2 cap r')).map fun j' ↦ routeBitFromW cap h k r' j').length =
        2 ^ r - 1 := by
      simp only [List.length_flatMap, List.length_map, List.length_range]
      have hsum : ∀ L ≤ h, ((List.range L).map fun r' ↦ cappedPow2 cap r').sum = 2 ^ L - 1 := by
        intro L hL
        induction L with
        | zero => simp
        | succ t ih =>
          have hct : cappedPow2 cap t = 2 ^ t := by
            rw [cappedPow2_eq]
            exact min_eq_right ((Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega)).trans hcap)
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, ih (by omega), hct, pow_succ, mul_two]
          have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by norm_num)
          omega
      exact hsum r (by omega)
    have hcr : cappedPow2 cap r = 2 ^ r := by
      rw [cappedPow2_eq]
      exact min_eq_right ((Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega)).trans hcap)
    rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
    rw [getD_append_left _ _ (by simp [hlen_pre, hcr]; omega),
      getD_append_right _ _ (by rw [hlen_pre]; omega)]
    rw [hlen_pre, Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range, hcr]; exact hj)]
    simp [hcr, routeBitFromW_eq hcap]

lemma getD_encodeGridCircuitFromW_data {p D : ℕ} (C : LayeredCircuit) (x : List Bool)
    {i : ℕ} (hi : i < 2 ^ p) :
    (encodeGridCircuitFromW p (2 ^ p) D C x).getD i false = x.getD i false := by
  unfold encodeGridCircuitFromW
  rw [getD_append_left _ _ (by simp [hi])]
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp

private lemma getD_encodeGridCircuitFromW_layer {p D : ℕ} (C : LayeredCircuit) (x : List Bool)
    {ℓ off : ℕ} (hℓ : ℓ < D) (hoff : off < univStrideW (2 ^ p)) :
    (encodeGridCircuitFromW p (2 ^ p) D C x).getD (univLayerCtrlW (2 ^ p) ℓ + off) false =
      (encodeLayerCtrlFromW p (2 ^ p) (C.layers.getD ℓ [])).getD off false := by
  unfold encodeGridCircuitFromW univLayerCtrlW
  rw [getD_append_right _ _ (by simp; omega)]
  have hsub : 2 ^ p + ℓ * univStrideW (2 ^ p) + off -
      ((List.range (2 ^ p)).map fun i ↦ x.getD i false).length =
      ℓ * univStrideW (2 ^ p) + off := by simp; omega
  rw [hsub]
  have hfm := getD_flatMap_const_length (List.range D)
    (fun ℓ' ↦ encodeLayerCtrlFromW p (2 ^ p) (C.layers.getD ℓ' []))
    (univStrideW (2 ^ p))
    (fun ℓ' _ ↦ length_encodeLayerCtrlFromW _)
    (i := ℓ) (by simp [hℓ]) hoff false
  simpa using hfm

private lemma length_encodeRowBlock (p : ℕ) (layer : List GateCode) :
    ((List.range (2 ^ p)).flatMap fun i' ↦
      encodeRouteBitsFromW (4 * 2 ^ p) (p + 2) (portOfWire (2 ^ p) layer i')).length =
      4 * 2 ^ p * 2 ^ p := by
  have hcap1 : 2 ^ (p + 2) ≤ 4 * 2 ^ p := by simp [pow_add]; ring_nf; rfl
  simp only [List.length_flatMap, length_encodeRouteBitsFromW hcap1, List.map_const',
    List.sum_replicate, smul_eq_mul, List.length_range, pow_add]
  ring

private lemma getD_encodeLayerCtrlFromW_row {p : ℕ} (layer : List GateCode) {i off : ℕ}
    (hi : i < 2 ^ p) (hoff : off < 4 * 2 ^ p) :
    (encodeLayerCtrlFromW p (2 ^ p) layer).getD (i * (4 * 2 ^ p) + off) false =
      (encodeRouteBitsFromW (4 * 2 ^ p) (p + 2) (portOfWire (2 ^ p) layer i)).getD off false := by
  have hcap1 : 2 ^ (p + 2) ≤ 4 * 2 ^ p := by simp [pow_add]; ring_nf; rfl
  have hlen1 := length_encodeRowBlock p layer
  unfold encodeLayerCtrlFromW
  rw [List.append_assoc, getD_append_left _ _ (by
    rw [hlen1]
    have : (i + 1) * (4 * 2 ^ p) ≤ 2 ^ p * (4 * 2 ^ p) := Nat.mul_le_mul_right _ hi
    nlinarith)]
  have hfm := getD_flatMap_const_length (List.range (2 ^ p))
    (fun i' ↦ encodeRouteBitsFromW (4 * 2 ^ p) (p + 2) (portOfWire (2 ^ p) layer i'))
    (4 * 2 ^ p) (fun i' _ ↦ by rw [length_encodeRouteBitsFromW hcap1, pow_add]; ring)
    (i := i) (j := off) (by simp [hi]) hoff false
  rwa [List.getElem_range] at hfm

private lemma getD_encodeLayerCtrlFromW_col {p : ℕ} (layer : List GateCode) {k off : ℕ}
    (hk : k < 4 * 2 ^ p) (hoff : off < 2 ^ p) :
    (encodeLayerCtrlFromW p (2 ^ p) layer).getD (4 * 2 ^ p * 2 ^ p + (k * 2 ^ p + off)) false =
      (encodeRouteBitsFromW (4 * 2 ^ p) p (wireOfPort layer k)).getD off false := by
  have hcap2 : 2 ^ p ≤ 4 * 2 ^ p := by omega
  have hlen1 := length_encodeRowBlock p layer
  have hlen2 : ((List.range (4 * 2 ^ p)).flatMap fun k' ↦
      encodeRouteBitsFromW (4 * 2 ^ p) p (wireOfPort layer k')).length =
      4 * 2 ^ p * 2 ^ p := by
    simp only [List.length_flatMap, length_encodeRouteBitsFromW hcap2, List.map_const',
      List.sum_replicate, smul_eq_mul, List.length_range]
  unfold encodeLayerCtrlFromW
  rw [List.append_assoc, getD_append_right _ _ (by rw [hlen1]; omega), hlen1,
    Nat.add_sub_cancel_left, getD_append_left _ _ (by
      rw [hlen2]
      have : (k + 1) * 2 ^ p ≤ (4 * 2 ^ p) * 2 ^ p := Nat.mul_le_mul_right _ hk
      nlinarith)]
  have hfm := getD_flatMap_const_length (List.range (4 * 2 ^ p))
    (fun k' ↦ encodeRouteBitsFromW (4 * 2 ^ p) p (wireOfPort layer k'))
    (2 ^ p) (fun k' _ ↦ length_encodeRouteBitsFromW hcap2 _)
    (i := k) (j := off) (by simp [hk]) hoff false
  rwa [List.getElem_range] at hfm

lemma getD_encodeGridCircuitFromW_rowActive {p D : ℕ} (C : LayeredCircuit) (x : List Bool)
    {ℓ i : ℕ} (hℓ : ℓ < D) (hi : i < 2 ^ p) :
    (encodeGridCircuitFromW p (2 ^ p) D C x).getD (univRowCtrlW (2 ^ p) ℓ i) false =
      (portOfWire (2 ^ p) (C.layers.getD ℓ []) i).isSome := by
  have hcap1 : 2 ^ (p + 2) ≤ 4 * 2 ^ p := by simp [pow_add]; ring_nf; rfl
  have hWpos : 0 < 2 ^ p := pow_pos (by norm_num) p
  have hoff : i * (4 * 2 ^ p) < univStrideW (2 ^ p) := by
    unfold univStrideW
    have : (i + 1) * (4 * 2 ^ p) ≤ 2 ^ p * (4 * 2 ^ p) := Nat.mul_le_mul_right _ hi
    nlinarith
  change (encodeGridCircuitFromW p (2 ^ p) D C x).getD
    (univLayerCtrlW (2 ^ p) ℓ + i * (4 * 2 ^ p)) false = _
  rw [getD_encodeGridCircuitFromW_layer C x hℓ hoff, ← add_zero (i * (4 * 2 ^ p)),
    getD_encodeLayerCtrlFromW_row _ hi (by omega), getD_encodeRouteBitsFromW_zero hcap1]

lemma getD_encodeGridCircuitFromW_rowTree {p D : ℕ} (C : LayeredCircuit) (x : List Bool)
    {ℓ i r j : ℕ} (hℓ : ℓ < D) (hi : i < 2 ^ p) (hr : r < p + 2) (hj : j < 2 ^ r) :
    (encodeGridCircuitFromW p (2 ^ p) D C x).getD
      (univRowCtrlW (2 ^ p) ℓ i + 1 + (2 ^ r - 1 + j)) false =
      match portOfWire (2 ^ p) (C.layers.getD ℓ []) i with
      | none => false
      | some k => routeBit (p + 2) k r j := by
  have hcap1 : 2 ^ (p + 2) ≤ 4 * 2 ^ p := by simp [pow_add]; ring_nf; rfl
  have hjlt : 1 + (2 ^ r - 1 + j) < 4 * 2 ^ p := by
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 2 ^ (r + 1) ≤ 2 ^ (p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ, mul_two] at h2; omega
  have hoff : i * (4 * 2 ^ p) + (1 + (2 ^ r - 1 + j)) < univStrideW (2 ^ p) := by
    unfold univStrideW
    have : (i + 1) * (4 * 2 ^ p) ≤ 2 ^ p * (4 * 2 ^ p) := Nat.mul_le_mul_right _ hi
    nlinarith
  have hidx : univRowCtrlW (2 ^ p) ℓ i + 1 + (2 ^ r - 1 + j) =
      univLayerCtrlW (2 ^ p) ℓ + (i * (4 * 2 ^ p) + (1 + (2 ^ r - 1 + j))) := by
    unfold univRowCtrlW; omega
  rw [hidx, getD_encodeGridCircuitFromW_layer C x hℓ hoff,
    getD_encodeLayerCtrlFromW_row _ hi hjlt, getD_encodeRouteBitsFromW_tree hcap1 _ hr hj]

lemma getD_encodeGridCircuitFromW_colActive {p D : ℕ} (C : LayeredCircuit) (x : List Bool)
    {ℓ k : ℕ} (hℓ : ℓ < D) (hk : k < 4 * 2 ^ p) :
    (encodeGridCircuitFromW p (2 ^ p) D C x).getD (univColCtrlW (2 ^ p) ℓ k) false =
      (wireOfPort (C.layers.getD ℓ []) k).isSome := by
  have hcap2 : 2 ^ p ≤ 4 * 2 ^ p := by omega
  have hWpos : 0 < 2 ^ p := pow_pos (by norm_num) p
  have hoff : 4 * 2 ^ p * 2 ^ p + k * 2 ^ p < univStrideW (2 ^ p) := by
    unfold univStrideW
    have : (k + 1) * 2 ^ p ≤ (4 * 2 ^ p) * 2 ^ p := Nat.mul_le_mul_right _ hk
    nlinarith
  have hidx : univColCtrlW (2 ^ p) ℓ k =
      univLayerCtrlW (2 ^ p) ℓ + (4 * 2 ^ p * 2 ^ p + k * 2 ^ p) := by
    unfold univColCtrlW; omega
  rw [hidx, getD_encodeGridCircuitFromW_layer C x hℓ hoff, ← add_zero (k * 2 ^ p),
    getD_encodeLayerCtrlFromW_col _ hk hWpos, getD_encodeRouteBitsFromW_zero hcap2]

lemma getD_encodeGridCircuitFromW_colTree {p D : ℕ} (C : LayeredCircuit) (x : List Bool)
    {ℓ k r j : ℕ} (hℓ : ℓ < D) (hk : k < 4 * 2 ^ p) (hr : r < p) (hj : j < 2 ^ r) :
    (encodeGridCircuitFromW p (2 ^ p) D C x).getD
      (univColCtrlW (2 ^ p) ℓ k + 1 + (2 ^ r - 1 + j)) false =
      match wireOfPort (C.layers.getD ℓ []) k with
      | none => false
      | some i => routeBit p i r j := by
  have hcap2 : 2 ^ p ≤ 4 * 2 ^ p := by omega
  have hjlt : 1 + (2 ^ r - 1 + j) < 2 ^ p := by
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 2 ^ (r + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ, mul_two] at h2; omega
  have hoff : 4 * 2 ^ p * 2 ^ p + (k * 2 ^ p + (1 + (2 ^ r - 1 + j))) < univStrideW (2 ^ p) := by
    unfold univStrideW
    have : (k + 1) * 2 ^ p ≤ (4 * 2 ^ p) * 2 ^ p := Nat.mul_le_mul_right _ hk
    nlinarith
  have hidx : univColCtrlW (2 ^ p) ℓ k + 1 + (2 ^ r - 1 + j) =
      univLayerCtrlW (2 ^ p) ℓ + (4 * 2 ^ p * 2 ^ p + (k * 2 ^ p + (1 + (2 ^ r - 1 + j)))) := by
    unfold univColCtrlW; omega
  rw [hidx, getD_encodeGridCircuitFromW_layer C x hℓ hoff,
    getD_encodeLayerCtrlFromW_col _ hk hjlt, getD_encodeRouteBitsFromW_tree hcap2 _ hr hj]

lemma getD_encodeGridCircuitFromW_gateFlags {p D : ℕ} (C : LayeredCircuit) (x : List Bool)
    {ℓ g f : ℕ} (hℓ : ℓ < D) (hg : g < 2 ^ p) (hf : f < 4) :
    (encodeGridCircuitFromW p (2 ^ p) D C x).getD (univGateCtrlW (2 ^ p) ℓ g + f) false =
      (encodeGateFlags (C.layers.getD ℓ []) g).getD f false := by
  set W := 2 ^ p
  have hcap1 : 2 ^ (p + 2) ≤ 4 * W := by simp [W, pow_add]; ring_nf; rfl
  have hcap2 : 2 ^ p ≤ 4 * W := by omega
  have hoff : 8 * W * W + (g * 4 + f) < univStrideW W := by
    unfold univStrideW; omega
  have hidx : univGateCtrlW W ℓ g + f =
      univLayerCtrlW W ℓ + (8 * W * W + (g * 4 + f)) := by
    unfold univGateCtrlW; omega
  rw [hidx, getD_encodeGridCircuitFromW_layer C x hℓ hoff]
  unfold encodeLayerCtrlFromW
  have hlen12 :
      (((List.range W).flatMap fun i' ↦
        encodeRouteBitsFromW (4 * W) (p + 2) (portOfWire W (C.layers.getD ℓ []) i')) ++
      ((List.range (4 * W)).flatMap fun k' ↦
        encodeRouteBitsFromW (4 * W) p (wireOfPort (C.layers.getD ℓ []) k'))).length =
      8 * W * W := by
    simp only [List.length_append, List.length_flatMap, length_encodeRouteBitsFromW hcap1,
      length_encodeRouteBitsFromW hcap2, List.map_const', List.sum_replicate, smul_eq_mul,
      List.length_range, pow_add, W]
    ring
  rw [getD_append_right _ _ (by rw [hlen12]; omega), hlen12, Nat.add_sub_cancel_left]
  have hfm := getD_flatMap_const_length (List.range W)
    (fun g' ↦ encodeGateFlags (C.layers.getD ℓ []) g') 4
    (fun g' _ ↦ by unfold encodeGateFlags; split_ifs <;> rfl)
    (i := g) (by simp [hg]) hf false
  simpa using hfm

end Papers.arxiv_2608_19158
