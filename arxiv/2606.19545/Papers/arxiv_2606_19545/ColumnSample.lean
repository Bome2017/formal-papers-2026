/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Cifuentes, "Complexity of
   detecting large coefficients in the Pauli basis", arXiv:2606.19545,
   https://arxiv.org/abs/2606.19545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19545.Defs
public import Papers.arxiv_2606_19545.BasicLemmas
public import Papers.arxiv_2606_19545.GaussElim
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import Cslib.Probability.PMF
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Column-sampling circuit and Pauli expectation identity (Lemma 4.3)

This module constructs the reversible column-sampling state preparation circuit
`columnSampleCircuit` preparing `ρ_{G, t} = 𝔼_V[|V⟩⟨V|]` (`main.tex:469-489`), proves its
exact pure-state and reduced density matrix semantics, proves **Lemma 4.3 (`lem:key-identity-v2`,
`main.tex:516-603`)**, and establishes polynomial-time computability of the circuit gates.
-/

public section

namespace Papers.arxiv_2606_19545

open Cslib Cslib.Quantum Cslib.Complexity Cslib.BitString Cslib.Probability Turing.MultiTapeTM
open Finset Matrix
open scoped BigOperators ENNReal

/-! ### Column-sampling circuit `columnSampleCircuit` and Lemma 4.3 (`lem:key-identity-v2`) -/

private theorem list_all_congr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- Prefix AND chain computing `⋀_{u ≤ b} sample[u]` into `scratchBase + b` (`b < d`). -/
def prefixAndCodes (sBase scratchBase d : ℕ) : List GateCode :=
  match d with
  | 0 => []
  | d' + 1 =>
    (false, scratchBase, [sBase]) ::
      (List.range d').map fun b =>
        (false, scratchBase + b + 1, [scratchBase + b, sBase + b + 1])

/-- `NOT` gates flipping every `0`-bit of `lowBits d j` on register `sBase .. sBase + d - 1`. -/
def flipZeroBitsCodes (sBase d j : ℕ) : List GateCode :=
  let bits := Cslib.BitString.lowBits d j
  (List.range d).flatMap fun b =>
    if bits.getD b false then [] else [(false, sBase + b, [])]

/-- CNOT gates adding column `j` of `rows` into output qubits `0 .. rows.length - 1` controlled by
`ctrl`. -/
def xorColCodes (rows : List (List Bool)) (ctrl j : ℕ) : List GateCode :=
  (List.range rows.length).flatMap fun i =>
    if (rows.getD i []).getD j false then [(false, i, [ctrl])] else []

/-- Uncomputed multi-controlled column-XOR gadget for sample register `sBase` and column `j`. -/
def columnXorGadget (rows : List (List Bool)) (sBase scratchBase d j : ℕ) : List GateCode :=
  let flips := flipZeroBitsCodes sBase d j
  let ands := prefixAndCodes sBase scratchBase d
  flips ++ ands ++ xorColCodes rows (scratchBase + (d - 1)) j ++ ands.reverse ++ flips

/-- Full classical post-Hadamard block of the column-sampling circuit. -/
def columnSampleClassicalCodes (rows : List (List Bool)) (m d k : ℕ) : List GateCode :=
  let r := rows.length
  let scratchBase := r + k * d
  (List.range k).flatMap fun s =>
    (List.range m).flatMap fun j =>
      columnXorGadget rows (r + s * d) scratchBase d j

/-- **State preparation circuit for `ρ_{G, t}` (`main.tex:469-489`)**: prepares uniform
superpositions over `k` `d`-bit column indices (`N = 2^d`), reversibly computes the `𝔽₂`-sum of
the `k` sampled padded columns into the `rows.length`-qubit output register while uncomputing the
`d` scratch qubits, and discards the `k * d + d` auxiliary qubits. -/
abbrev columnSampleCircuit (rows : List (List Bool)) (m d k : ℕ) : StatePrepCircuit where
  outQubits := rows.length
  auxQubits := k * d + d
  gates := hadamardCodes rows.length (k * d) ++ columnSampleClassicalCodes rows m d k

/-! #### Classical correctness of `columnXorGadget` and `columnSampleClassicalCodes` -/

private theorem isClassical_flipZeroBitsCodes {W sBase d j : ℕ} (hW : sBase + d ≤ W) :
    GateCode.IsClassical W (flipZeroBitsCodes sBase d j) := by
  refine GateCode.IsClassical.flatMap fun b hb => ?_
  have hb' : b < d := List.mem_range.mp hb
  split_ifs
  · intro g hg; simp at hg
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩

private theorem readBit_classicalRun_flipZeroBitsCodes {W sBase d j : ℕ} (hW : sBase + d ≤ W)
    (X : Fin W → Bool) (p : ℕ) :
    readBit (GateCode.classicalRun (flipZeroBitsCodes sBase d j) X) p =
      if _h : sBase ≤ p ∧ p < sBase + d then
        xor (readBit X p) !((Cslib.BitString.lowBits d j).getD (p - sBase) false)
      else readBit X p := by
  have hcl := isClassical_flipZeroBitsCodes (j := j) hW
  have hread : ∀ g ∈ flipZeroBitsCodes sBase d j, ∀ g' ∈ flipZeroBitsCodes sBase d j,
      g.2.1 ∉ g'.2.2 := by
    intro _ _ g' hg'
    simp only [flipZeroBitsCodes, List.mem_flatMap, List.mem_range] at hg'
    obtain ⟨b, _, hb⟩ := hg'
    split_ifs at hb
    · simp at hb
    · obtain rfl := List.mem_singleton.mp hb; simp
  rw [GateCode.readBit_classicalRun_of_forall_notMem hcl hread, flipZeroBitsCodes,
    List.foldl_flatMap]
  have hstep : ∀ (acc : Bool) (b : ℕ),
      (if (Cslib.BitString.lowBits d j).getD b false = true then []
        else [((false, sBase + b, []) : GateCode)]).foldl
        (fun acc g => acc ^^ (decide (p = g.2.1) && g.2.2.all (readBit X))) acc =
      (acc ^^ (decide (p = sBase + b) && !((Cslib.BitString.lowBits d j).getD b false))) := by
    intro acc b
    cases (Cslib.BitString.lowBits d j).getD b false <;> simp
  simp_rw [hstep]
  by_cases hp : sBase ≤ p ∧ p < sBase + d
  · rw [dite_eq_left hp]
    rw [GateCode.foldl_xor_range d (p - sBase) _ (readBit X p) fun b _ hne => by
      have : p ≠ sBase + b := by omega
      simp [this]]
    have hlt : p - sBase < d := by omega
    have hpeq : p = sBase + (p - sBase) := by omega
    simp only [hlt, ← hpeq, decide_true, Bool.true_and]
  · rw [dite_eq_right hp]
    rw [GateCode.foldl_xor_range d d _ (readBit X p) fun b hb _ => by
      have : p ≠ sBase + b := by omega
      simp [this]]
    simp

private theorem isClassical_prefixAndCodes {W sBase scratchBase d : ℕ}
    (hdisj : sBase + d ≤ scratchBase) (hW : scratchBase + d ≤ W) :
    GateCode.IsClassical W (prefixAndCodes sBase scratchBase d) := by
  cases d with
  | zero => intro g hg; simp [prefixAndCodes] at hg
  | succ d' =>
    refine GateCode.IsClassical.cons.mpr ⟨⟨rfl, by simp [GateCode.WellFormed]; omega⟩, ?_⟩
    intro g hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
    have hb' : b < d' := List.mem_range.mp hb
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩

private theorem readBit_classicalRun_prefixAndCodes {W sBase scratchBase d : ℕ}
    (hdisj : sBase + d ≤ scratchBase) (hW : scratchBase + d ≤ W)
    (X : Fin W → Bool) (hzero : ∀ b < d, readBit X (scratchBase + b) = false) (p : ℕ) :
    readBit (GateCode.classicalRun (prefixAndCodes sBase scratchBase d) X) p =
      if _h : scratchBase ≤ p ∧ p < scratchBase + d then
        (List.range (p - scratchBase + 1)).all fun u => readBit X (sBase + u)
      else readBit X p := by
  cases d with
  | zero => simp [prefixAndCodes]
  | succ d' =>
    -- Prove by induction on the prefix length `t ≤ d'` after the initial CNOT.
    suffices h : ∀ t ≤ d', ∀ q,
        readBit (GateCode.classicalRun (((false, scratchBase, [sBase]) : GateCode) ::
          (List.range t).map fun b =>
            ((false, scratchBase + b + 1, [scratchBase + b, sBase + b + 1]) : GateCode)) X) q =
          if scratchBase ≤ q ∧ q < scratchBase + (t + 1) then
            (List.range (q - scratchBase + 1)).all fun u => readBit X (sBase + u)
          else readBit X q by
      simpa only [prefixAndCodes, dite_eq_ite] using h d' le_rfl p
    intro t ht
    induction t with
    | zero =>
      intro q
      simp only [List.range_zero, List.map_nil, GateCode.classicalRun_cons,
        GateCode.classicalRun_nil, GateCode.readBit_classicalStep, GateCode.target_mk,
        GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true]
      by_cases hq : scratchBase ≤ q ∧ q < scratchBase + 1
      · have hqeq : q = scratchBase := by omega
        subst hqeq
        have hlt : q < W := by omega
        have h0 := hzero 0 (by omega)
        rw [Nat.add_zero] at h0
        simp [hq, hlt, h0]
      · have hqne : q ≠ scratchBase := by omega
        rw [ite_eq_right hq]
        simp [hqne]
    | succ t ih =>
      intro q
      have hsplit :
          (((false, scratchBase, [sBase]) : GateCode) ::
            (List.range (t + 1)).map fun b =>
              ((false, scratchBase + b + 1, [scratchBase + b, sBase + b + 1]) : GateCode)) =
          (((false, scratchBase, [sBase]) : GateCode) ::
            (List.range t).map fun b =>
              ((false, scratchBase + b + 1, [scratchBase + b, sBase + b + 1]) : GateCode)) ++
          [((false, scratchBase + t + 1, [scratchBase + t, sBase + t + 1]) : GateCode)] := by
        rw [List.range_succ, List.map_append, List.map_singleton, List.cons_append]
      rw [hsplit, GateCode.classicalRun_append, GateCode.classicalRun_cons,
        GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
      have hih := ih (by omega)
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
        Bool.and_true, hih]
      have hlt : scratchBase + t + 1 < W := by omega
      have hs_not : ¬(scratchBase ≤ sBase + t + 1 ∧ sBase + t + 1 < scratchBase + (t + 1)) := by
        omega
      by_cases hq : scratchBase ≤ q ∧ q < scratchBase + (t + 1 + 1)
      · rw [ite_eq_left hq]
        by_cases hql : q = scratchBase + t + 1
        · subst hql
          have hnot : ¬(scratchBase ≤ scratchBase + t + 1 ∧
              scratchBase + t + 1 < scratchBase + (t + 1)) := by omega
          have hin : scratchBase ≤ scratchBase + t ∧
              scratchBase + t < scratchBase + (t + 1) := by omega
          have h0 := hzero (t + 1) (by omega)
          rw [← Nat.add_assoc] at h0
          rw [ite_eq_right hnot, ite_eq_left hin, ite_eq_right hs_not, h0]
          simp only [hlt, and_self, decide_true, Bool.true_and, Bool.false_xor]
          have hsub1 : scratchBase + t + 1 - scratchBase + 1 = t + 2 := by omega
          have hsub2 : scratchBase + t - scratchBase + 1 = t + 1 := by omega
          rw [hsub1, hsub2]
          conv_rhs => rw [show t + 2 = (t + 1) + 1 from rfl, List.range_succ, List.all_append,
            List.all_cons, List.all_nil, Bool.and_true]
          simp [Nat.add_assoc]
        · have hin : scratchBase ≤ q ∧ q < scratchBase + (t + 1) := by omega
          simp [hql, hin]
      · have hqne : q ≠ scratchBase + t + 1 := by omega
        have hnot : ¬(scratchBase ≤ q ∧ q < scratchBase + (t + 1)) := by omega
        simp [hq, hqne, hnot]

private theorem isClassical_xorColCodes {W ctrl j : ℕ} {rows : List (List Bool)}
    (hctrl : rows.length ≤ ctrl) (hW : ctrl < W) :
    GateCode.IsClassical W (xorColCodes rows ctrl j) := by
  refine GateCode.IsClassical.flatMap fun i hi => ?_
  have hi' : i < rows.length := List.mem_range.mp hi
  split_ifs
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  · intro g hg; simp at hg

private theorem readBit_classicalRun_xorColCodes {W ctrl j : ℕ} {rows : List (List Bool)}
    (hctrl : rows.length ≤ ctrl) (hW : ctrl < W) (X : Fin W → Bool) (p : ℕ) :
    readBit (GateCode.classicalRun (xorColCodes rows ctrl j) X) p =
      if p < rows.length then
        xor (readBit X p) ((rows.getD p []).getD j false && readBit X ctrl)
      else readBit X p := by
  have hcl := isClassical_xorColCodes (j := j) hctrl hW
  have hread : ∀ g ∈ xorColCodes rows ctrl j, ∀ g' ∈ xorColCodes rows ctrl j, g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    simp only [xorColCodes, List.mem_flatMap, List.mem_range] at hg hg'
    obtain ⟨i, hi, hgi⟩ := hg
    obtain ⟨i', _, hgi'⟩ := hg'
    split_ifs at hgi <;> split_ifs at hgi'
    · obtain rfl := List.mem_singleton.mp hgi
      obtain rfl := List.mem_singleton.mp hgi'
      simp; omega
    · simp at hgi'
    · simp at hgi
    · simp at hgi
  rw [GateCode.readBit_classicalRun_of_forall_notMem hcl hread, xorColCodes, List.foldl_flatMap]
  have hstep : ∀ (acc : Bool) (i : ℕ),
      (if (rows.getD i []).getD j false = true then [((false, i, [ctrl]) : GateCode)] else []).foldl
        (fun acc g => acc ^^ (decide (p = g.2.1) && g.2.2.all (readBit X))) acc =
      (acc ^^ (decide (p = i) && ((rows.getD i []).getD j false && readBit X ctrl))) := by
    intro acc i
    cases (rows.getD i []).getD j false <;> simp
  simp_rw [hstep]
  by_cases hp : p < rows.length
  · rw [ite_eq_left hp]
    rw [GateCode.foldl_xor_range rows.length p _ (readBit X p) fun i _ hne => by simp [Ne.symm hne]]
    simp [hp]
  · rw [ite_eq_right hp]
    rw [GateCode.foldl_xor_range rows.length rows.length _ (readBit X p) fun i hi _ => by
      have : p ≠ i := by omega
      simp [this]]
    simp

private theorem classicalRun_reverse_eq_unrun {W : ℕ} (gs : List GateCode) (X : Fin W → Bool) :
    GateCode.classicalRun gs.reverse X = GateCode.classicalUnrun gs X := by
  induction gs generalizing X with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, GateCode.classicalRun_append, GateCode.classicalRun_cons,
      GateCode.classicalRun_nil, GateCode.classicalUnrun_cons, ih]

private theorem isClassical_reverse {W : ℕ} {gs : List GateCode} (h : GateCode.IsClassical W gs) :
    GateCode.IsClassical W gs.reverse := by
  intro g hg
  exact h g (List.mem_reverse.mp hg)

private theorem isClassical_columnXorGadget {W sBase scratchBase d j : ℕ} {rows : List (List Bool)}
    (hd : 0 < d) (hr : rows.length ≤ sBase) (hdisj : sBase + d ≤ scratchBase)
    (hW : scratchBase + d ≤ W) :
    GateCode.IsClassical W (columnXorGadget rows sBase scratchBase d j) := by
  have hflips := isClassical_flipZeroBitsCodes (W := W) (sBase := sBase) (d := d) (j := j)
    (by omega)
  have hands := isClassical_prefixAndCodes (W := W) hdisj hW
  have hxor := isClassical_xorColCodes (W := W) (rows := rows) (j := j)
    (ctrl := scratchBase + (d - 1)) (by omega) (by omega)
  unfold columnXorGadget
  exact GateCode.IsClassical.append.mpr
    ⟨GateCode.IsClassical.append.mpr
      ⟨GateCode.IsClassical.append.mpr
        ⟨GateCode.IsClassical.append.mpr ⟨hflips, hands⟩, hxor⟩,
        isClassical_reverse hands⟩, hflips⟩

private theorem readBit_classicalRun_columnXorGadget {W sBase scratchBase d j : ℕ}
    {rows : List (List Bool)} (hd : 0 < d) (hr : rows.length ≤ sBase)
    (hdisj : sBase + d ≤ scratchBase) (hW : scratchBase + d ≤ W) (X : Fin W → Bool)
    (hzero : ∀ b < d, readBit X (scratchBase + b) = false) (p : ℕ) :
    readBit (GateCode.classicalRun (columnXorGadget rows sBase scratchBase d j) X) p =
      if p < rows.length then
        xor (readBit X p)
          ((rows.getD p []).getD j false &&
            (List.range d).all fun u =>
              readBit X (sBase + u) == (Cslib.BitString.lowBits d j).getD u false)
      else readBit X p := by
  let flips := flipZeroBitsCodes sBase d j
  let ands := prefixAndCodes sBase scratchBase d
  let xors := xorColCodes rows (scratchBase + (d - 1)) j
  have hands_cl := isClassical_prefixAndCodes (W := W) hdisj hW
  let X1 := GateCode.classicalRun flips X
  let X2 := GateCode.classicalRun ands X1
  let X3 := GateCode.classicalRun xors X2
  let X4 := GateCode.classicalRun ands.reverse X3
  have hX1 (q : ℕ) : readBit X1 q =
      if sBase ≤ q ∧ q < sBase + d then
        xor (readBit X q) !((Cslib.BitString.lowBits d j).getD (q - sBase) false)
      else readBit X q := by
    simpa only [X1, flips, dite_eq_ite] using
      readBit_classicalRun_flipZeroBitsCodes (W := W) (sBase := sBase) (j := j) (by omega) X q
  have hX1_zero : ∀ b < d, readBit X1 (scratchBase + b) = false := by
    intro b hb
    rw [hX1, ite_eq_right (by omega)]
    exact hzero b hb
  have hX2 (q : ℕ) : readBit X2 q =
      if scratchBase ≤ q ∧ q < scratchBase + d then
        (List.range (q - scratchBase + 1)).all fun u => readBit X1 (sBase + u)
      else readBit X1 q := by
    simpa only [X2, ands, dite_eq_ite] using
      readBit_classicalRun_prefixAndCodes (W := W) hdisj hW X1 hX1_zero q
  have hctrl_val : readBit X2 (scratchBase + (d - 1)) =
      (List.range d).all fun u =>
        readBit X (sBase + u) == (Cslib.BitString.lowBits d j).getD u false := by
    rw [hX2, ite_eq_left (by omega)]
    have hsub : scratchBase + (d - 1) - scratchBase + 1 = d := by omega
    rw [hsub]
    refine list_all_congr fun u hu => ?_
    have hu' : u < d := List.mem_range.mp hu
    rw [hX1, ite_eq_left (by omega)]
    have husub : sBase + u - sBase = u := by omega
    rw [husub]
    cases readBit X (sBase + u) <;> cases (Cslib.BitString.lowBits d j).getD u false <;> rfl
  have hX3 (q : ℕ) : readBit X3 q =
      if q < rows.length then
        xor (readBit X q) ((rows.getD q []).getD j false && readBit X2 (scratchBase + (d - 1)))
      else readBit X2 q := by
    rw [show X3 = GateCode.classicalRun xors X2 from rfl,
      readBit_classicalRun_xorColCodes (by omega) (by omega)]
    by_cases hq : q < rows.length
    · rw [ite_eq_left hq, ite_eq_left hq, hX2, ite_eq_right (by omega), hX1,
        ite_eq_right (by omega)]
    · rw [ite_eq_right hq, ite_eq_right hq]
  have hX4_eq : ∀ q, readBit X4 q =
      if q < rows.length then readBit X3 q else readBit X1 q := by
    -- Let `Y` agree with `X3` on `< rows.length` and with `X1` on `≥ rows.length`.
    let Y : Fin W → Bool := fun i =>
      if i.val < rows.length then readBit X3 i.val else readBit X1 i.val
    have hrunY : GateCode.classicalRun ands Y = X3 := by
      have hY_zero : ∀ b < d, readBit Y (scratchBase + b) = false := by
        intro b hb
        rw [readBit_of_lt _ (by omega)]
        simp only [Y, show ¬(scratchBase + b < rows.length) by omega, ↓reduceIte]
        exact hX1_zero b hb
      refine funext_readBit fun q => ?_
      rw [readBit_classicalRun_prefixAndCodes hdisj hW Y hY_zero]
      by_cases hq : scratchBase ≤ q ∧ q < scratchBase + d
      · rw [dite_eq_left hq, hX3, ite_eq_right (by omega), hX2, ite_eq_left hq]
        refine list_all_congr fun u hu => ?_
        have hu' : u < d := by have := List.mem_range.mp hu; omega
        rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
        simp [Y, show ¬(sBase + u < rows.length) by omega]
      · rw [dite_eq_right hq]
        by_cases hqr : q < rows.length
        · rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
          simp [Y, hqr]
        · by_cases hqW : q < W
          · rw [readBit_of_lt _ hqW, hX3, ite_eq_right hqr, hX2, ite_eq_right hq,
              readBit_of_lt _ hqW]
            simp [Y, hqr]
          · rw [readBit_of_le _ (not_lt.mp hqW), readBit_of_le _ (not_lt.mp hqW)]
    have hX4Y : X4 = Y := by
      dsimp only [X4]
      rw [classicalRun_reverse_eq_unrun, ← hrunY, GateCode.classicalUnrun_classicalRun hands_cl]
    intro q
    rw [hX4Y]
    by_cases hqW : q < W
    · rw [readBit_of_lt _ hqW]
    · rw [readBit_of_le _ (not_lt.mp hqW), ite_eq_right (by omega),
        readBit_of_le _ (not_lt.mp hqW)]
  have hfinal : readBit (GateCode.classicalRun (columnXorGadget rows sBase scratchBase d j) X) p =
      readBit (GateCode.classicalRun flips X4) p := by
    simp only [columnXorGadget, flips, ands, xors, X4, X3, X2, X1, GateCode.classicalRun_append]
  rw [hfinal, readBit_classicalRun_flipZeroBitsCodes (by omega), hX4_eq]
  by_cases hp : p < rows.length
  · rw [dite_eq_right (by omega), ite_eq_left hp, ite_eq_left hp, hX3, ite_eq_left hp, hctrl_val]
  · rw [ite_eq_right hp]
    by_cases hps : sBase ≤ p ∧ p < sBase + d
    · rw [dite_eq_left hps, ite_eq_right hp, hX1, ite_eq_left hps, Bool.xor_assoc, Bool.xor_self,
        Bool.xor_false]
    · rw [dite_eq_right hps, ite_eq_right hp, hX1, ite_eq_right hps]

/-- Split a `k * d`-bit sample string into its `k` `d`-bit column indices in `Fin (2 ^ d)`. -/
def sampleIndicesEquiv (d k : ℕ) : (Fin (k * d) → Bool) ≃ (Fin k → Fin (2 ^ d)) where
  toFun s t := Cslib.BitString.equivFin d fun b : Fin d =>
    s ⟨t.val * d + b.val, by
      have := Nat.mul_le_mul_right d (show t.val + 1 ≤ k by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega⟩
  invFun J idx :=
    let t : Fin k := ⟨idx.val / d, by
      have hlt : idx.val < d * k := by have h := idx.isLt; nlinarith
      exact Nat.div_lt_of_lt_mul hlt⟩
    let b : Fin d := ⟨idx.val % d, by
      have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => by
        have hlt := idx.isLt; nlinarith
      exact Nat.mod_lt _ hd⟩
    (Cslib.BitString.equivFin d).symm (J t) b
  left_inv s := by
    funext idx
    simp only [Equiv.symm_apply_apply]
    congr 1
    exact Fin.ext (by
      have := Nat.div_add_mod idx.val d
      rw [mul_comm] at this
      exact this)
  right_inv J := by
    funext t
    apply (Cslib.BitString.equivFin d).symm.injective
    funext b
    have hd : 0 < d := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 b)
    simp only [Equiv.symm_apply_apply]
    have hdiv : (t.val * d + b.val) / d = t.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt b.isLt, Nat.zero_add]
    have hmod : (t.val * d + b.val) % d = b.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
    have ht : (⟨(t.val * d + b.val) / d, by
      have hlt : t.val * d + b.val < d * k := by nlinarith [t.isLt, b.isLt]
      exact Nat.div_lt_of_lt_mul hlt⟩ : Fin k) = t := Fin.ext hdiv
    have hb : (⟨(t.val * d + b.val) % d, Nat.mod_lt _ hd⟩ : Fin d) = b := Fin.ext hmod
    simp only [ht, hb]

/-- The `𝔽₂`-sum of the `k` sampled padded columns of `rows` (in `Fin rows.length → Bool`). -/
def sampleColSum (rows : List (List Bool)) (m d k : ℕ) (s : Fin (k * d) → Bool) :
    Fin rows.length → Bool :=
  fun i => zmod2ToBool (∑ t : Fin k,
    let j := (sampleIndicesEquiv d k s t).val
    if j < m then boolToZMod2 ((rows.getD i.val []).getD j false) else 0)

/-- Embed `s : Fin (k * d) → Bool` into `Fin (k * d + d) → Bool` by appending `d` zeros. -/
def padAuxZeros (d k : ℕ) (s : Fin (k * d) → Bool) : Fin (k * d + d) → Bool :=
  fun j => if hj : j.val < k * d then s ⟨j.val, hj⟩ else false

@[simp]
theorem padAuxZeros_castAdd (d k : ℕ) (s : Fin (k * d) → Bool) (i : Fin (k * d)) :
    padAuxZeros d k s (Fin.castAdd d i) = s i := by
  simp [padAuxZeros, i.isLt]

@[simp]
theorem padAuxZeros_natAdd (d k : ℕ) (s : Fin (k * d) → Bool) (j : Fin d) :
    padAuxZeros d k s (Fin.natAdd (k * d) j) = false := by
  have hge : ¬(k * d + j.val < k * d) := by omega
  simp [padAuxZeros, hge]

theorem padAuxZeros_injective (d k : ℕ) : Function.Injective (padAuxZeros d k) := by
  intro s₁ s₂ h
  funext i
  have hi := congrFun h ⟨i.val, by omega⟩
  simpa only [padAuxZeros, dite_eq_left i.isLt] using hi

theorem isClassical_columnSampleClassicalCodes {rows : List (List Bool)} {m d k : ℕ}
    (hd : 0 < d) :
    GateCode.IsClassical (rows.length + (k * d + d))
      (columnSampleClassicalCodes rows m d k) := by
  refine GateCode.IsClassical.flatMap fun s hs => GateCode.IsClassical.flatMap fun j _ => ?_
  have hs' : s < k := List.mem_range.mp hs
  have hsd : (s + 1) * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hsd
  exact isClassical_columnXorGadget hd (by omega) (by omega) (by omega)

theorem wellFormed_columnSampleCircuit {rows : List (List Bool)} {m d k : ℕ} (hd : 0 < d) :
    (columnSampleCircuit rows m d k).WellFormed := by
  rw [StatePrepCircuit.wellFormed_iff]
  intro g hg
  simp only [List.mem_append] at hg
  rcases hg with hg | hg
  · exact wellFormed_hadamardCodes
      (by change rows.length + k * d ≤ rows.length + (k * d + d); omega) g hg
  · exact (isClassical_columnSampleClassicalCodes (rows := rows) (m := m) (k := k) hd g hg).2

/-- Exact action of `columnSampleClassicalCodes` on `|0^r, s, 0^d⟩`: it writes `sampleColSum s`
into the output register, leaves `s` untouched, and leaves the `d` scratch qubits at `0`. -/
theorem classicalRun_columnSampleClassicalCodes {rows : List (List Bool)} {m d k : ℕ}
    (hd : 0 < d) (hmN : m ≤ 2 ^ d) (s : Fin (k * d) → Bool) :
    GateCode.classicalRun (columnSampleClassicalCodes rows m d k)
      (glue (blockEmb rows.length (by omega : rows.length + k * d ≤ rows.length + (k * d + d)))
        s (fun _ => false)) =
      (splitRegisterEquiv rows.length (k * d + d)).symm
        (sampleColSum rows m d k s, padAuxZeros d k s) := by
  let r := rows.length
  let N := r + (k * d + d)
  let hkd : r + k * d ≤ N := by omega
  let X0 : Fin N → Bool := glue (blockEmb r hkd) s (fun _ => false)
  have hX0_read (p : ℕ) : readBit X0 p =
      if h : r ≤ p ∧ p < r + k * d then s ⟨p - r, by omega⟩ else false := by
    by_cases hp : p < N
    · rw [readBit_of_lt _ hp]
      dsimp only [X0]
      rw [glue_blockEmb_apply]
    · rw [readBit_of_le _ (not_lt.mp hp), dite_eq_right (by omega)]
  have hmatch (t : Fin k) (j : ℕ) (hj : j < m) :
      ((List.range d).all fun u =>
        readBit X0 (r + t.val * d + u) == (Cslib.BitString.lowBits d j).getD u false) =
      decide ((sampleIndicesEquiv d k s t).val = j) := by
    have hjN : j < 2 ^ d := lt_of_lt_of_le hj hmN
    have hlow := Cslib.BitString.lowBits_eq_ofFn_equivFin_symm d ⟨j, hjN⟩
    have hchunk (u : Fin d) :
        readBit X0 (r + t.val * d + u.val) =
          s ⟨t.val * d + u.val, by
            have := Nat.mul_le_mul_right d (show t.val + 1 ≤ k by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega⟩ := by
      have hlt : t.val * d + u.val < k * d := by
        have := Nat.mul_le_mul_right d (show t.val + 1 ≤ k by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      rw [hX0_read, dite_eq_left (by omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
    constructor
    · intro hall
      have heq_fn : (fun u : Fin d => s ⟨t.val * d + u.val, by
            have := Nat.mul_le_mul_right d (show t.val + 1 ≤ k by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega⟩) =
          (Cslib.BitString.equivFin d).symm ⟨j, hjN⟩ := by
        funext u
        have hu := hall u.val (List.mem_range.mpr u.isLt)
        rw [beq_iff_eq, hchunk u, hlow, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp), List.getElem_ofFn, Option.getD_some] at hu
        exact hu
      have hfin : sampleIndicesEquiv d k s t = ⟨j, hjN⟩ := by
        simp only [sampleIndicesEquiv, Equiv.coe_fn_mk]
        rw [heq_fn, Equiv.apply_symm_apply]
      exact congrArg Fin.val hfin
    · intro heq u hu
      have hu' : u < d := List.mem_range.mp hu
      have hfin : sampleIndicesEquiv d k s t = ⟨j, hjN⟩ := Fin.ext heq
      have hfn := congrArg (Cslib.BitString.equivFin d).symm hfin
      simp only [sampleIndicesEquiv, Equiv.coe_fn_mk] at hfn
      rw [Equiv.symm_apply_apply] at hfn
      rw [beq_iff_eq, hchunk ⟨u, hu'⟩, hlow, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hu']), List.getElem_ofFn, Option.getD_some]
      exact congrFun hfn ⟨u, hu'⟩
  -- Induct over `sIdx ≤ k` and `jIdx ≤ m`.
  have hinner (t : Fin k) (Y : Fin N → Bool)
      (hY_sample : ∀ q, r ≤ q → q < r + k * d → readBit Y q = readBit X0 q)
      (hY_scratch : ∀ b < d, readBit Y (r + k * d + b) = false) (p : ℕ) :
      readBit (GateCode.classicalRun
        ((List.range m).flatMap fun j => columnXorGadget rows (r + t.val * d) (r + k * d) d j) Y)
        p =
      if p < r then
        xor (readBit Y p)
          (let j := (sampleIndicesEquiv d k s t).val
           if j < m then (rows.getD p []).getD j false else false)
      else readBit Y p := by
    suffices h : ∀ m' ≤ m, ∀ q,
        readBit (GateCode.classicalRun
          ((List.range m').flatMap fun j =>
            columnXorGadget rows (r + t.val * d) (r + k * d) d j) Y) q =
        if q < r then
          xor (readBit Y q)
            (let j := (sampleIndicesEquiv d k s t).val
             if j < m' then (rows.getD q []).getD j false else false)
        else readBit Y q from h m le_rfl p
    intro m' hm'
    induction m' with
    | zero => intro q; simp
    | succ m' ih =>
      intro q
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        GateCode.classicalRun_append]
      let Y' := GateCode.classicalRun
        ((List.range m').flatMap fun j => columnXorGadget rows (r + t.val * d) (r + k * d) d j) Y
      have hY' := ih (by omega)
      have hY'_zero : ∀ b < d, readBit Y' (r + k * d + b) = false := fun b hb => by
        rw [hY', ite_eq_right (by omega)]
        exact hY_scratch b hb
      have hsd : r + t.val * d + d ≤ r + k * d := by
        have := Nat.mul_le_mul_right d (show t.val + 1 ≤ k by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      rw [readBit_classicalRun_columnXorGadget hd (by omega) hsd (by omega) Y' hY'_zero]
      by_cases hqr : q < r
      · rw [ite_eq_left hqr, ite_eq_left hqr, hY', ite_eq_left hqr]
        have hall_eq :
            ((List.range d).all fun u =>
              readBit Y' (r + t.val * d + u) == (Cslib.BitString.lowBits d m').getD u false) =
            decide ((sampleIndicesEquiv d k s t).val = m') := by
          rw [← hmatch t m' (by omega)]
          refine list_all_congr fun u hu => ?_
          have hu' : u < d := List.mem_range.mp hu
          rw [hY', ite_eq_right (by omega), hY_sample _ (by omega) (by omega)]
        rw [hall_eq, Bool.xor_assoc]
        congr 1
        by_cases hlt : (sampleIndicesEquiv d k s t).val < m'
        · have hlt1 : (sampleIndicesEquiv d k s t).val < m' + 1 := by omega
          have hne : (sampleIndicesEquiv d k s t).val ≠ m' := by omega
          simp [hlt, hlt1, hne]
        · by_cases heq : (sampleIndicesEquiv d k s t).val = m'
          · simp [heq]
          · have hnot1 : ¬((sampleIndicesEquiv d k s t).val < m' + 1) := by omega
            simp [hlt, hnot1, heq]
      · rw [ite_eq_right hqr, ite_eq_right hqr, hY', ite_eq_right hqr]
  -- Outer induction over `k' ≤ k`.
  have houter : ∀ k', (hk' : k' ≤ k) → ∀ p,
      readBit (GateCode.classicalRun
        ((List.range k').flatMap fun t =>
          (List.range m).flatMap fun j =>
            columnXorGadget rows (r + t * d) (r + k * d) d j) X0) p =
      if p < r then
        zmod2ToBool (∑ t : Fin k',
          let j := (sampleIndicesEquiv d k s ⟨t.val, by omega⟩).val
          if j < m then boolToZMod2 ((rows.getD p []).getD j false) else 0)
      else readBit X0 p := by
    intro k' hk'
    induction k' with
    | zero =>
      intro p
      simp only [List.range_zero, List.flatMap_nil, GateCode.classicalRun_nil,
        Finset.univ_eq_empty, Finset.sum_empty, zmod2ToBool_zero]
      by_cases hp : p < r
      · rw [ite_eq_left hp, hX0_read, dite_eq_right (by omega)]
      · rw [ite_eq_right hp]
    | succ k' ih =>
      intro p
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        GateCode.classicalRun_append]
      let Y := GateCode.classicalRun
        ((List.range k').flatMap fun t =>
          (List.range m).flatMap fun j =>
            columnXorGadget rows (r + t * d) (r + k * d) d j) X0
      have hY := ih (by omega)
      rw [hinner ⟨k', by omega⟩ Y
        (fun q hq1 hq2 => by rw [hY, ite_eq_right (by omega)])
        (fun b hb => by rw [hY, ite_eq_right (by omega), hX0_read, dite_eq_right (by omega)])]
      by_cases hp : p < r
      · rw [ite_eq_left hp, ite_eq_left hp, hY, ite_eq_left hp, Fin.sum_univ_castSucc]
        apply boolToZMod2_injective
        rw [boolToZMod2_xor, boolToZMod2_zmod2ToBool, boolToZMod2_zmod2ToBool]
        congr 1
        dsimp only [Fin.val_last]
        split_ifs <;> simp [boolToZMod2_false]
      · rw [ite_eq_right hp, ite_eq_right hp, hY, ite_eq_right hp]
  refine funext_readBit fun p => ?_
  by_cases hp : p < N
  · change readBit (GateCode.classicalRun
      ((List.range k).flatMap fun t =>
        (List.range m).flatMap fun j =>
          columnXorGadget rows (r + t * d) (r + k * d) d j) X0) p = _
    rw [houter k le_rfl p]
    conv_rhs => rw [readBit_of_lt _ hp]
    by_cases hpr : p < r
    · rw [ite_eq_left hpr]
      have hcast : (⟨p, hp⟩ : Fin (r + (k * d + d))) = Fin.castAdd (k * d + d) ⟨p, hpr⟩ :=
        Fin.ext rfl
      rw [hcast, splitRegisterEquiv_symm_castAdd]
      rfl
    · rw [ite_eq_right hpr, hX0_read]
      have hnat : (⟨p, hp⟩ : Fin (r + (k * d + d))) = Fin.natAdd r ⟨p - r, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hnat, splitRegisterEquiv_symm_natAdd]
      by_cases hpkd : p < r + k * d
      · rw [dite_eq_left (by omega)]
        simp [padAuxZeros, show p - r < k * d by omega]
      · rw [dite_eq_right (by omega)]
        simp [padAuxZeros, show ¬(p - r < k * d) by omega]
  · rw [readBit_of_le _ (not_lt.mp hp), readBit_of_le _ (not_lt.mp hp)]

/-- Exact pure state vector of `columnSampleCircuit` before tracing out auxiliary qubits (also
reused in the pure-state hardness proof of Proposition 5.1). -/
theorem columnSampleCircuit_pureVec_eq {rows : List (List Bool)} {m d k : ℕ}
    (hd : 0 < d) (hmN : m ≤ 2 ^ d) :
    (columnSampleCircuit rows m d k).pureVec =
      ∑ s : Fin (k * d) → Bool,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k * d) •
          ket ((splitRegisterEquiv rows.length (k * d + d)).symm
            (sampleColSum rows m d k s, padAuxZeros d k s)) := by
  rw [StatePrepCircuit.pureVec_eq]
  dsimp only [columnSampleCircuit, Circuit.run]
  rw [Circuit.ofCodes_append, Circuit.eval_append,
    eval_hadamardCodes_ket (by omega : rows.length + k * d ≤ rows.length + (k * d + d))
      (fun _ => false) (fun _ => rfl),
    map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, Circuit.eval_ofCodes_ket (isClassical_columnSampleClassicalCodes hd),
    classicalRun_columnSampleClassicalCodes hd hmN s]

/-- The column-sampling probability distribution `V = V^{(1)} ⊕ ⋯ ⊕ V^{(k)}` on `𝔽₂^r`
(`main.tex:406-416`). -/
noncomputable def columnSamplePMF {r m : ℕ} (G : Matrix (Fin r) (Fin m) (ZMod 2)) (d k : ℕ) :
    PMF (Fin r → ZMod 2) :=
  (PMF.uniformOfFintype (Fin k → Fin (2 ^ d))).map fun J =>
    ∑ t : Fin k, fun i : Fin r => if h : (J t).val < m then G i ⟨(J t).val, h⟩ else 0

/-- The reduced state prepared by `columnSampleCircuit` is literally the diagonal density matrix
`ρ_{G, t} = 𝔼_V[|V⟩⟨V|]` (`main.tex:419, 483-488`). -/
theorem columnSampleCircuit_preparedState_eq {rows : List (List Bool)} {m d k : ℕ}
    (hd : 0 < d) (hmN : m ≤ 2 ^ d) :
    (columnSampleCircuit rows m d k).preparedState =
      diagonalDensityMatrix (columnSamplePMF (rowsToMatrix m rows) d k) := by
  ext a a'
  rw [StatePrepCircuit.preparedState_apply, diagonalDensityMatrix_apply]
  have hpure := columnSampleCircuit_pureVec_eq (rows := rows) (m := m) (d := d) (k := k) hd hmN
  let e := splitRegisterEquiv rows.length (k * d + d)
  let amp : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k * d)
  have hamp_mul : amp * star amp = (((2 ^ (k * d) : ℕ) : ℝ)⁻¹ : ℂ) := by
    have h1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
        (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only [amp]
    rw [star_pow, ← mul_pow, h1, ← Complex.ofReal_pow, inv_pow]
    norm_cast
  have hof (c : Fin rows.length → Bool) (b : Fin (k * d + d) → Bool) :
      (columnSampleCircuit rows m d k).pureVec.ofLp (e.symm (c, b)) =
        ∑ s : Fin (k * d) → Bool,
          if c = sampleColSum rows m d k s ∧ b = padAuxZeros d k s then amp else 0 := by
    rw [hpure, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
    have hiff : e.symm (c, b) = e.symm (sampleColSum rows m d k s, padAuxZeros d k s) ↔
        c = sampleColSum rows m d k s ∧ b = padAuxZeros d k s := by
      rw [e.symm.injective.eq_iff, Prod.mk.injEq]
    exact if_congr hiff rfl rfl
  change ∑ b : Fin (k * d + d) → Bool,
      (columnSampleCircuit rows m d k).pureVec.ofLp (e.symm (a, b)) *
        star ((columnSampleCircuit rows m d k).pureVec.ofLp (e.symm (a', b))) = _
  simp_rw [hof]
  by_cases haa' : a = a'
  · subst haa'
    rw [ite_eq_left rfl]
    have hterm (b : Fin (k * d + d) → Bool) :
        (∑ s : Fin (k * d) → Bool,
          if a = sampleColSum rows m d k s ∧ b = padAuxZeros d k s then amp else 0) *
        star (∑ s : Fin (k * d) → Bool,
          if a = sampleColSum rows m d k s ∧ b = padAuxZeros d k s then amp else 0) =
        ∑ s : Fin (k * d) → Bool,
          if a = sampleColSum rows m d k s ∧ b = padAuxZeros d k s then amp * star amp else 0 := by
      by_cases hb : ∃ s, b = padAuxZeros d k s
      · obtain ⟨s₀, rfl⟩ := hb
        have hsing (x : ℂ) :
            (∑ s : Fin (k * d) → Bool,
              if a = sampleColSum rows m d k s ∧ padAuxZeros d k s₀ = padAuxZeros d k s
              then x else 0) =
            if a = sampleColSum rows m d k s₀ then x else 0 := by
          rw [Finset.sum_eq_single s₀]
          · simp
          · intro s _ hs
            have hne : padAuxZeros d k s₀ ≠ padAuxZeros d k s :=
              fun h => hs (padAuxZeros_injective d k h).symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsing, hsing]
        split_ifs <;> simp
      · push Not at hb
        simp [hb]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner (s : Fin (k * d) → Bool) :
        (∑ b : Fin (k * d + d) → Bool,
          if a = sampleColSum rows m d k s ∧ b = padAuxZeros d k s then amp * star amp else 0) =
        if a = sampleColSum rows m d k s then (((2 ^ (k * d) : ℕ) : ℝ)⁻¹ : ℂ) else 0 := by
      rw [Finset.sum_eq_single (padAuxZeros d k s)]
      · rw [hamp_mul]; simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    -- Compute the PMF value on the RHS.
    unfold columnSamplePMF
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin]
    have hcard_eq :
        (univ.filter fun s : Fin (k * d) → Bool => a = sampleColSum rows m d k s).card =
        (univ.filter fun J : Fin k → Fin (2 ^ d) =>
          (fun i => boolToZMod2 (a i)) =
            ∑ t : Fin k, fun i : Fin rows.length =>
              if h : (J t).val < m then rowsToMatrix m rows i ⟨(J t).val, h⟩ else 0).card := by
      refine Finset.card_bij (fun s _ => sampleIndicesEquiv d k s) ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter] at hs ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hs.2]
        funext i
        simp only [sampleColSum, boolToZMod2_zmod2ToBool, Finset.sum_apply, rowsToMatrix_apply,
          dite_eq_ite]
      · intro s₁ _ s₂ _ h; exact (sampleIndicesEquiv d k).injective h
      · intro J hJ
        rw [Finset.mem_filter] at hJ
        refine ⟨(sampleIndicesEquiv d k).symm J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Equiv.apply_symm_apply _ _⟩
        funext i
        have hi := congrFun hJ.2 i
        simp only [sampleColSum, Equiv.apply_symm_apply, rowsToMatrix_apply,
          Finset.sum_apply, dite_eq_ite] at hi ⊢
        rw [← hi, zmod2ToBool_boolToZMod2]
    have hpow : (2 ^ d) ^ k = 2 ^ (k * d) := by rw [← pow_mul, mul_comm]
    rw [hcard_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast, hpow]
    push_cast
    rfl
  · rw [ite_eq_right haa']
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : ∃ s, b = padAuxZeros d k s
    · obtain ⟨s₀, rfl⟩ := hb
      have hsing (c : Fin rows.length → Bool) :
          (∑ s : Fin (k * d) → Bool,
            if c = sampleColSum rows m d k s ∧ padAuxZeros d k s₀ = padAuxZeros d k s
            then amp else 0) =
          if c = sampleColSum rows m d k s₀ then amp else 0 := by
        rw [Finset.sum_eq_single s₀]
        · simp
        · intro s _ hs
          have hne : padAuxZeros d k s₀ ≠ padAuxZeros d k s :=
            fun h => hs (padAuxZeros_injective d k h).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsing a, hsing a']
      by_cases h1 : a = sampleColSum rows m d k s₀
      · have h2 : a' ≠ sampleColSum rows m d k s₀ := fun h => haa' (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]
    · push Not at hb
      simp [hb]

/-- **Lemma 4.3 (Part 1, `lem:key-identity-v2`, `main.tex:516-522`)**: For every `x ∈ 𝔽₂^r`,
`Tr(Z^x ρ_{G, t}) = (1 - 2 wt(x G) / N)^k`. -/
theorem lem_key_identity_Z {r m d k : ℕ} (hmN : m ≤ 2 ^ d)
    (G : Matrix (Fin r) (Fin m) (ZMod 2)) (x : Fin r → ZMod 2) :
    pauliExpect (pauliZString x) (diagonalDensityMatrix (columnSamplePMF G d k)) =
      (((1 - 2 * (hammingNorm (x ᵥ* G) : ℝ) / ((2 ^ d : ℕ) : ℝ)) ^ k : ℝ) : ℂ) := by
  rw [diagonal_pauli_Z_expect]
  let gTilde : Fin (2 ^ d) → Fin r → ZMod 2 := fun j =>
    if h : j.val < m then fun i => G i ⟨j.val, h⟩ else 0
  let f : (Fin k → Fin (2 ^ d)) → Fin r → ZMod 2 := fun J => ∑ t : Fin k, gTilde (J t)
  have hf_eq : columnSamplePMF G d k = (PMF.uniformOfFintype (Fin k → Fin (2 ^ d))).map f := by
    unfold columnSamplePMF
    congr 1
    funext J
    refine Finset.sum_congr rfl fun t _ => ?_
    funext i
    dsimp only [gTilde]
    split_ifs <;> rfl
  rw [hf_eq]
  have hsum_push :
      (∑ v : Fin r → ZMod 2,
        ((((PMF.uniformOfFintype (Fin k → Fin (2 ^ d))).map f v).toReal : ℝ) : ℂ) *
          (-1 : ℂ) ^ (x ⬝ᵥ v).val) =
      (((((2 ^ d : ℕ) : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
        ∑ J : Fin k → Fin (2 ^ d), (-1 : ℂ) ^ (x ⬝ᵥ f J).val := by
    have hpmf (v : Fin r → ZMod 2) :
        (((PMF.uniformOfFintype (Fin k → Fin (2 ^ d))).map f v).toReal : ℂ) =
        (((((2 ^ d : ℕ) : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
          ∑ J : Fin k → Fin (2 ^ d), if v = f J then (1 : ℂ) else 0 := by
      rw [PMF.map_apply, tsum_fintype]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ENNReal.toReal_mul,
        ENNReal.toReal_natCast, ENNReal.toReal_inv]
      push_cast
      ring
    simp_rw [hpmf, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp
  rw [hsum_push]
  have hprod_term (J : Fin k → Fin (2 ^ d)) :
      (-1 : ℂ) ^ (x ⬝ᵥ f J).val = ∏ t : Fin k, (-1 : ℂ) ^ (x ⬝ᵥ gTilde (J t)).val := by
    have hdot : x ⬝ᵥ f J = ∑ t : Fin k, x ⬝ᵥ gTilde (J t) := by
      simp only [f, dotProduct, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hdot, neg_one_pow_zmod2_sum]
  simp_rw [hprod_term]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (j : Fin (2 ^ d)) => (-1 : ℂ) ^ (x ⬝ᵥ gTilde j).val)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbias := bias_weight_padded_eq hmN G gTilde (fun _ => rfl) x
  have hbiasC :
      (∑ j : Fin (2 ^ d), (-1 : ℂ) ^ (x ⬝ᵥ gTilde j).val) =
        (((2 ^ d : ℕ) : ℝ) - 2 * (hammingNorm (x ᵥ* G) : ℝ) : ℝ) := by
    rw [← hbias, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  rw [hbiasC, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  congr 1
  have hNpos : ((2 ^ d : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← inv_pow, ← mul_pow]
  congr 1
  field_simp [hNpos]

/-- **Lemma 4.3 (Part 2, `lem:key-identity-v2`, `main.tex:523-524`)**: Every Pauli string
containing at least one `X` or `Y` has expectation zero on `ρ_{G, t}`. -/
theorem lem_key_identity_XY {r m d k : ℕ} (G : Matrix (Fin r) (Fin m) (ZMod 2))
    {P : PauliString r} (hP : ∃ i : Fin r, P i = .X ∨ P i = .Y) :
    pauliExpect P (diagonalDensityMatrix (columnSamplePMF G d k)) = 0 :=
  diagonal_pauli_XY_expect _ hP


section ColumnSamplePolyTime

attribute [local irreducible] encUnary encNat encBits encBool encPair encList

private theorem polytime_prefixAndCodes :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => prefixAndCodes p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encGateCode) := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  have hsB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).trans
      (ComputableInPolyTime.fst encUnary encUnary)
  have hsc : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).trans
      (ComputableInPolyTime.snd encUnary encUnary)
  have hd : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
  have hd0 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decide (p.2 = 0)) encIn encBool :=
    ComputableInPolyTime.unary_beq hd (ComputableInPolyTime.const 0)
  have hhead : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => ((false, p.1.2, [p.1.1]) : GateCode)) encIn encGateCode :=
    ((ComputableInPolyTime.const false).prod
      (hsc.prod ((hsB.prod (ComputableInPolyTime.const [])).trans
        (ComputableInPolyTime.cons encUnary)))).of_enc_eq fun _ => rfl
  have hrng := (ComputableInPolyTime.unary_sub' hd (ComputableInPolyTime.const 1)).trans
    ComputableInPolyTime.range
  have htail : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => (List.range (p.2 - 1)).map fun b =>
        ((false, p.1.2 + b + 1, [p.1.2 + b, p.1.1 + b + 1]) : GateCode))
      encIn (encList encGateCode) := by
    let encQ := encPair encIn encUnary
    have hsQ := (ComputableInPolyTime.fst encIn encUnary).trans hsB
    have hscQ := (ComputableInPolyTime.fst encIn encUnary).trans hsc
    have hbQ := ComputableInPolyTime.snd encIn encUnary
    have hscb := ComputableInPolyTime.unary_add' hscQ hbQ
    have hscb1 := ComputableInPolyTime.unary_add' hscb (ComputableInPolyTime.const 1)
    have hsb1 := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hsQ hbQ) (ComputableInPolyTime.const 1)
    have hcs := (hscb.prod ((hsb1.prod (ComputableInPolyTime.const [])).trans
      (ComputableInPolyTime.cons encUnary))).trans (ComputableInPolyTime.cons encUnary)
    have hg : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
          ((false, q.1.1.2 + q.2 + 1, [q.1.1.2 + q.2, q.1.1.1 + q.2 + 1]) : GateCode))
        encQ encGateCode :=
      ((ComputableInPolyTime.const false).prod (hscb1.prod hcs)).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.mapWithInput
      (f := fun (p : (ℕ × ℕ) × ℕ) (b : ℕ) =>
        ((false, p.1.2 + b + 1, [p.1.2 + b, p.1.1 + b + 1]) : GateCode)) hrng hg
  have hcons := (hhead.prod htail).trans (ComputableInPolyTime.cons encGateCode)
  exact (ComputableInPolyTime.ite' hd0 (ComputableInPolyTime.const []) hcons).of_enc_eq fun p =>
    congrArg (encList encGateCode) (by cases p.2 <;> simp [prefixAndCodes])

private theorem polytime_flipZeroBitsCodes :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => flipZeroBitsCodes p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encGateCode) := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  have hsB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).trans
      (ComputableInPolyTime.fst encUnary encUnary)
  have hd : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).trans
      (ComputableInPolyTime.snd encUnary encUnary)
  have hj : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
  have hlow : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => Cslib.BitString.lowBits p.1.2 p.2)
      encIn encBits :=
    ComputableInPolyTime.bitsLow hd (hj.trans ComputableInPolyTime.unary_to_binary)
  have hbody : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        if (Cslib.BitString.lowBits q.1.1.2 q.1.2).getD q.2 false then []
        else [((false, q.1.1.1 + q.2, []) : GateCode)])
      (encPair encIn encUnary) (encList encGateCode) := by
    let encQ := encPair encIn encUnary
    have hbit := (((ComputableInPolyTime.fst encIn encUnary).trans hlow).prod
      (ComputableInPolyTime.snd encIn encUnary)).trans (ComputableInPolyTime.bitsGetD false)
    have ht := ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.fst encIn encUnary).trans hsB)
      (ComputableInPolyTime.snd encIn encUnary)
    have hgate : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℕ) × ℕ => [((false, q.1.1.1 + q.2, []) : GateCode)])
        encQ (encList encGateCode) :=
      ((((ComputableInPolyTime.const false).prod
        (ht.prod (ComputableInPolyTime.const []))).of_enc_eq fun _ => rfl).prod
        (ComputableInPolyTime.const [])).trans (ComputableInPolyTime.cons encGateCode)
    exact ComputableInPolyTime.ite' hbit (ComputableInPolyTime.const []) hgate
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (p : (ℕ × ℕ) × ℕ) (b : ℕ) =>
      if (Cslib.BitString.lowBits p.1.2 p.2).getD b false then []
      else [((false, p.1.1 + b, []) : GateCode)])
    (hd.trans ComputableInPolyTime.range) hbody

private theorem polytime_xorColCodes :
    ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ => xorColCodes p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBits) encUnary) encUnary) (encList encGateCode) := by
  let encIn := encPair (encPair (encList encBits) encUnary) encUnary
  have hrows : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ => p.1.1)
      encIn (encList encBits) :=
    (ComputableInPolyTime.fst (encPair (encList encBits) encUnary) encUnary).trans
      (ComputableInPolyTime.fst (encList encBits) encUnary)
  have hctrl : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ => p.1.2)
      encIn encUnary :=
    (ComputableInPolyTime.fst (encPair (encList encBits) encUnary) encUnary).trans
      (ComputableInPolyTime.snd (encList encBits) encUnary)
  have hj : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ => p.2)
      encIn encUnary :=
    ComputableInPolyTime.snd (encPair (encList encBits) encUnary) encUnary
  have hrng := (hrows.trans (ComputableInPolyTime.length_list encBits)).trans
    ComputableInPolyTime.range
  have hbody : ComputableInPolyTime
      (fun q : ((List (List Bool) × ℕ) × ℕ) × ℕ =>
        if (q.1.1.1.getD q.2 []).getD q.1.2 false then [((false, q.2, [q.1.1.2]) : GateCode)]
        else [])
      (encPair encIn encUnary) (encList encGateCode) := by
    let encQ := encPair encIn encUnary
    have hrow := ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.fst encIn encUnary).trans hrows)
      (ComputableInPolyTime.snd encIn encUnary) []
    have hbit := (hrow.prod ((ComputableInPolyTime.fst encIn encUnary).trans hj)).trans
      (ComputableInPolyTime.bitsGetD false)
    have hctrlQ := (ComputableInPolyTime.fst encIn encUnary).trans hctrl
    have hcs := (hctrlQ.prod (ComputableInPolyTime.const [])).trans
      (ComputableInPolyTime.cons encUnary)
    have hgate : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × ℕ) × ℕ => [((false, q.2, [q.1.1.2]) : GateCode)])
        encQ (encList encGateCode) :=
      ((((ComputableInPolyTime.const false).prod
        ((ComputableInPolyTime.snd encIn encUnary).prod hcs)).of_enc_eq fun _ => rfl).prod
        (ComputableInPolyTime.const [])).trans (ComputableInPolyTime.cons encGateCode)
    exact ComputableInPolyTime.ite' hbit hgate (ComputableInPolyTime.const [])
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (p : (List (List Bool) × ℕ) × ℕ) (i : ℕ) =>
      if (p.1.1.getD i []).getD p.2 false then [((false, i, [p.1.2]) : GateCode)] else [])
    hrng hbody

theorem computableInPolyTime_columnSampleClassicalCodes :
    ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × (ℕ × ℕ) =>
        columnSampleClassicalCodes p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList encBits) encUnary) (encPair encUnary encUnary))
      (encList encGateCode) := by
  let encIn := encPair (encPair (encList encBits) encUnary) (encPair encUnary encUnary)
  have hrows : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × (ℕ × ℕ) => p.1.1)
      encIn (encList encBits) :=
    (ComputableInPolyTime.fst _ _).trans (ComputableInPolyTime.fst _ _)
  have hm : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × (ℕ × ℕ) => p.1.2)
      encIn encUnary :=
    (ComputableInPolyTime.fst _ _).trans (ComputableInPolyTime.snd _ _)
  have hd : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × (ℕ × ℕ) => p.2.1)
      encIn encUnary :=
    (ComputableInPolyTime.snd _ _).trans (ComputableInPolyTime.fst _ _)
  have hk : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × (ℕ × ℕ) => p.2.2)
      encIn encUnary :=
    (ComputableInPolyTime.snd _ _).trans (ComputableInPolyTime.snd _ _)
  have hinner : ComputableInPolyTime
      (fun q : ((List (List Bool) × ℕ) × (ℕ × ℕ)) × ℕ =>
        (List.range q.1.1.2).flatMap fun j =>
          columnXorGadget q.1.1.1 (q.1.1.1.length + q.2 * q.1.2.1)
            (q.1.1.1.length + q.1.2.2 * q.1.2.1) q.1.2.1 j)
      (encPair encIn encUnary) (encList encGateCode) := by
    let encQ := encPair encIn encUnary
    have hgadget : ComputableInPolyTime
        (fun z : (((List (List Bool) × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
          columnXorGadget z.1.1.1.1 (z.1.1.1.1.length + z.1.2 * z.1.1.2.1)
            (z.1.1.1.1.length + z.1.1.2.2 * z.1.1.2.1) z.1.1.2.1 z.2)
        (encPair encQ encUnary) (encList encGateCode) := by
      let encZ := encPair encQ encUnary
      have hrowsZ := ((ComputableInPolyTime.fst encQ encUnary).trans
        (ComputableInPolyTime.fst encIn encUnary)).trans hrows
      have hrZ := hrowsZ.trans (ComputableInPolyTime.length_list encBits)
      have hdZ := ((ComputableInPolyTime.fst encQ encUnary).trans
        (ComputableInPolyTime.fst encIn encUnary)).trans hd
      have hkZ := ((ComputableInPolyTime.fst encQ encUnary).trans
        (ComputableInPolyTime.fst encIn encUnary)).trans hk
      have hsZ := (ComputableInPolyTime.fst encQ encUnary).trans
        (ComputableInPolyTime.snd encIn encUnary)
      have hjZ := ComputableInPolyTime.snd encQ encUnary
      have hsBase := ComputableInPolyTime.unary_add' hrZ (ComputableInPolyTime.unary_mul' hsZ hdZ)
      have hscBase := ComputableInPolyTime.unary_add' hrZ (ComputableInPolyTime.unary_mul' hkZ hdZ)
      have hflips := ((hsBase.prod hdZ).prod hjZ).trans polytime_flipZeroBitsCodes
      have hands := ((hsBase.prod hscBase).prod hdZ).trans polytime_prefixAndCodes
      have hctrl := ComputableInPolyTime.unary_add' hscBase
        (ComputableInPolyTime.unary_sub' hdZ (ComputableInPolyTime.const 1))
      have hxors := ((hrowsZ.prod hctrl).prod hjZ).trans polytime_xorColCodes
      have handsRev := ComputableInPolyTime.listReverseWithInput hands
      exact (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend'
            (ComputableInPolyTime.listAppend' hflips hands) hxors) handsRev) hflips).of_enc_eq
        fun _ => congrArg (encList encGateCode) rfl
    exact ComputableInPolyTime.flatMapWithInput
      (f := fun (q : ((List (List Bool) × ℕ) × (ℕ × ℕ)) × ℕ) (j : ℕ) =>
        columnXorGadget q.1.1.1 (q.1.1.1.length + q.2 * q.1.2.1)
          (q.1.1.1.length + q.1.2.2 * q.1.2.1) q.1.2.1 j)
      (((ComputableInPolyTime.fst encIn encUnary).trans hm).trans ComputableInPolyTime.range)
      hgadget
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (p : (List (List Bool) × ℕ) × (ℕ × ℕ)) (s : ℕ) =>
      (List.range p.1.2).flatMap fun j =>
        columnXorGadget p.1.1 (p.1.1.length + s * p.2.1)
          (p.1.1.length + p.2.2 * p.2.1) p.2.1 j)
    (hk.trans ComputableInPolyTime.range) hinner


end ColumnSamplePolyTime

end Papers.arxiv_2606_19545
