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
public import Papers.arxiv_2608_19158.UniversalPromiseProblems

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Polylogarithmic-Depth Parallel Threshold Amplification: Construction & Polytime Bounds

This module defines the 5-gate zero-scratch reversible ripple-carry adder, the polylog-depth
binary adder tree, and the parallel threshold-amplified circuit `qncAmplify C x k ℓ`, and proves
its depth bound, well-formedness, and polynomial-time computability. Acceptance-probability
soundness is proved in `Papers.arxiv_2608_19158.QNCAmplify`.
All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_19158.qncAmplify`: polylog-depth parallel threshold-amplified circuit.

## Main results

* `Papers.arxiv_2608_19158.wellFormed_qncAmplify`.
* `Papers.arxiv_2608_19158.depth_qncAmplify_le`.
* `Papers.arxiv_2608_19158.computableInPolyTime_qncAmplify`.
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.Quantum Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 1: 5-Gate Zero-Scratch Full Adder & Ripple-Carry Adder Layers -/

/-- Five-layer zero-scratch reversible full adder: given clean `s = 0` and `co = 0`, computes
`s ← a ⊕ b ⊕ ci` and `co ← majority(a, b, ci)` without modifying `a`, `b`, or `ci`. -/
@[expose] def fullAdder5 (a b ci s co : ℕ) : List (List GateCode) :=
  [[(false, s, [a])],
   [(false, s, [b])],
   [(false, co, [a, b])],
   [(false, co, [ci, s])],
   [(false, s, [ci])]]

lemma fullAdder5_eq (a b ci s co : ℕ) :
    fullAdder5 a b ci s co =
      [[(false, s, [a])], [(false, s, [b])], [(false, co, [a, b])],
       [(false, co, [ci, s])], [(false, s, [ci])]] := rfl

/-- `B`-bit ripple-carry adder in `5 * B` parallel layers. -/
@[expose] def rippleAdderLayers (aBase bBase cBase sBase B : ℕ) : List (List GateCode) :=
  (List.range B).flatMap fun bit ↦
    fullAdder5 (aBase + bit) (bBase + bit) (cBase + bit) (sBase + bit) (cBase + bit + 1)

lemma rippleAdderLayers_eq (aBase bBase cBase sBase B : ℕ) :
    rippleAdderLayers aBase bBase cBase sBase B =
      (List.range B).flatMap fun bit ↦
        fullAdder5 (aBase + bit) (bBase + bit) (cBase + bit) (sBase + bit) (cBase + bit + 1) := rfl

/-- Little-endian natural number encoded on `B` consecutive wires starting at `base`. -/
@[expose] def ampReadNat {m : ℕ} (x : Fin m → Bool) (base B : ℕ) : ℕ :=
  ∑ b ∈ Finset.range B, if readBit x (base + b) then 2 ^ b else 0

lemma ampReadNat_eq {m : ℕ} (x : Fin m → Bool) (base B : ℕ) :
    ampReadNat x base B =
      ∑ b ∈ Finset.range B, if readBit x (base + b) then 2 ^ b else 0 := rfl

/-- A `B`-bit register encodes a natural number strictly less than `2 ^ B`. -/
lemma ampReadNat_lt_two_pow {m : ℕ} (x : Fin m → Bool) (base B : ℕ) :
    ampReadNat x base B < 2 ^ B := by
  induction B with
  | zero => simp [ampReadNat]
  | succ n ih =>
    unfold ampReadNat at ih ⊢
    rw [Finset.sum_range_succ, pow_succ]
    split_ifs <;> omega

private lemma fullAdder5_arith (a b ci : Bool) :
    (if a ^^ b ^^ ci then 1 else 0) +
      2 * (if (a && b) || (ci && (a ^^ b)) then 1 else 0) =
    (if a then 1 else 0) + (if b then 1 else 0) + (if ci then 1 else 0) := by
  cases a <;> cases b <;> cases ci <;> decide

private lemma fullAdder5_bounds {m a b ci s co : ℕ}
    (hlt : ∀ w ∈ [a, b, ci, s, co], w < m) :
    a < m ∧ b < m ∧ ci < m ∧ s < m ∧ co < m :=
  ⟨hlt a (by simp), hlt b (by simp), hlt ci (by simp), hlt s (by simp), hlt co (by simp)⟩

private lemma isClassical_fullAdder5 {m a b ci s co : ℕ}
    (hnd : [a, b, ci, s, co].Nodup)
    (hlt : ∀ w ∈ [a, b, ci, s, co], w < m) :
    GateCode.IsClassical m (fullAdder5 a b ci s co).flatten := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨ha, hb, hci, hs, hco⟩ := fullAdder5_bounds hlt
  intro g hg
  simp only [fullAdder5, List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨rfl, by simp, ?_, ?_⟩ <;> simp [hnd, Ne.symm, ha, hb, hci, hs, hco]

private lemma readBit_classicalRun_fullAdder5 {m a b ci s co : ℕ}
    (hnd : [a, b, ci, s, co].Nodup)
    (hlt : ∀ w ∈ [a, b, ci, s, co], w < m)
    (x : Fin m → Bool) (hs0 : readBit x s = false) (hco0 : readBit x co = false) (q : ℕ) :
    readBit (GateCode.classicalRun (fullAdder5 a b ci s co).flatten x) q =
      if q = s then readBit x a ^^ readBit x b ^^ readBit x ci
      else if q = co then
        (readBit x a && readBit x b) || (readBit x ci && (readBit x a ^^ readBit x b))
      else readBit x q := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨ha, hb, hci, hs, hco⟩ := fullAdder5_bounds hlt
  simp only [fullAdder5, List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append,
    List.nil_append, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
    GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
    List.all_cons, List.all_nil, Bool.and_true, hs, hco, and_true]
  have hne_as : a ≠ s := hnd.1.2.2.1
  have hne_bs : b ≠ s := hnd.2.1.2.1
  have hne_cs : ci ≠ s := hnd.2.2.1.1
  have hne_aco : a ≠ co := hnd.1.2.2.2
  have hne_bco : b ≠ co := hnd.2.1.2.2
  have hne_cco : ci ≠ co := hnd.2.2.1.2
  have hne_sco : s ≠ co := hnd.2.2.2.1
  by_cases hqs : q = s
  · subst hqs
    simp [hne_as, hne_bs, hne_cs, hne_cco, hne_sco, hs0]
  · by_cases hqco : q = co
    · subst hqco
      simp only [hne_as, hne_bs, hne_cs, hne_cco, hne_sco, Ne.symm hne_sco, hs0, hco0,
        ↓reduceIte, decide_true, decide_false, Bool.false_and, Bool.xor_false, Bool.false_xor,
        Bool.true_and]
      cases readBit x a <;> cases readBit x b <;> cases readBit x ci <;> decide
    · simp [hqs, hqco]

private lemma flatten_flatMap_eq {α β : Type*} (xs : List α) (f : α → List (List β)) :
    (xs.flatMap f).flatten = xs.flatMap (fun a ↦ (f a).flatten) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, List.flatten_append, ih]

private lemma nat_div_mod_inj {a₁ b₁ a₂ b₂ m : ℕ} (ha₁ : a₁ < m) (ha₂ : a₂ < m)
    (h : a₁ + b₁ * m = a₂ + b₂ * m) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hm : 0 < m := by omega
  have hmod := congrArg (· % m) h
  have hdiv := congrArg (· / m) h
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hmod
  rw [Nat.add_mul_div_right _ _ hm, Nat.add_mul_div_right _ _ hm,
    Nat.div_eq_of_lt ha₁, Nat.div_eq_of_lt ha₂, zero_add, zero_add] at hdiv
  exact ⟨hmod, hdiv⟩

private lemma wellFormedGateLayer_fullAdder5_getD {m a b ci s co step : ℕ}
    (hnd : [a, b, ci, s, co].Nodup)
    (hlt : ∀ w ∈ [a, b, ci, s, co], w < m) :
    WellFormedGateLayer m ((fullAdder5 a b ci s co).getD step []) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨ha, hb, hci, hs, hco⟩ := fullAdder5_bounds hlt
  rw [wellFormedGateLayer_iff]
  rcases step with _ | _ | _ | _ | _ | step <;>
    simp [fullAdder5, GateCode.WellFormed, gateCodeWires_eq, hnd, Ne.symm, ha, hb, hci, hs, hco]

/-- Every gate in `rippleAdderLayers` is classical and well-formed within `m` wires. -/
lemma isClassical_rippleAdderLayers {m aBase bBase cBase sBase B : ℕ}
    (ha : aBase + B ≤ m) (hb : bBase + B ≤ m) (hc : cBase + B + 1 ≤ m) (hs : sBase + B ≤ m)
    (hab : aBase + B ≤ bBase ∨ bBase + B ≤ aBase)
    (hac : aBase + B ≤ cBase ∨ cBase + B + 1 ≤ aBase)
    (has : aBase + B ≤ sBase ∨ sBase + B ≤ aBase)
    (hbc : bBase + B ≤ cBase ∨ cBase + B + 1 ≤ bBase)
    (hbs : bBase + B ≤ sBase ∨ sBase + B ≤ bBase)
    (hcs : cBase + B + 1 ≤ sBase ∨ sBase + B ≤ cBase) :
    GateCode.IsClassical m (rippleAdderLayers aBase bBase cBase sBase B).flatten := by
  unfold rippleAdderLayers
  rw [flatten_flatMap_eq]
  refine GateCode.IsClassical.flatMap fun bit hbit ↦ ?_
  have hlt := List.mem_range.mp hbit
  exact isClassical_fullAdder5
    (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
        ⟨by omega, by omega⟩, by omega⟩)
    (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; omega)

/-- Exact classical action of `rippleAdderLayers`: adds two `B`-bit registers into clean sum and
carry banks. -/
lemma classicalRun_rippleAdderLayers {m aBase bBase cBase sBase B : ℕ}
    (ha : aBase + B ≤ m) (hb : bBase + B ≤ m) (hc : cBase + B + 1 ≤ m) (hs : sBase + B ≤ m)
    (hab : aBase + B ≤ bBase ∨ bBase + B ≤ aBase)
    (hac : aBase + B ≤ cBase ∨ cBase + B + 1 ≤ aBase)
    (has : aBase + B ≤ sBase ∨ sBase + B ≤ aBase)
    (hbc : bBase + B ≤ cBase ∨ cBase + B + 1 ≤ bBase)
    (hbs : bBase + B ≤ sBase ∨ sBase + B ≤ bBase)
    (hcs : cBase + B + 1 ≤ sBase ∨ sBase + B ≤ cBase)
    (x : Fin m → Bool)
    (hs0 : ∀ b < B, readBit x (sBase + b) = false)
    (hc0 : ∀ b ≤ B, readBit x (cBase + b) = false) :
    let y := GateCode.classicalRun (rippleAdderLayers aBase bBase cBase sBase B).flatten x
    (∀ q, (¬(sBase ≤ q ∧ q < sBase + B)) → (¬(cBase + 1 ≤ q ∧ q < cBase + B + 1)) →
      readBit y q = readBit x q) ∧
    ampReadNat y sBase B + (if readBit y (cBase + B) then 2 ^ B else 0) =
      ampReadNat x aBase B + ampReadNat x bBase B := by
  have hind : ∀ n ≤ B,
      let y := GateCode.classicalRun
        ((List.range n).flatMap fun bit ↦
          (fullAdder5 (aBase + bit) (bBase + bit) (cBase + bit)
            (sBase + bit) (cBase + bit + 1)).flatten) x
      (∀ q, (¬(sBase ≤ q ∧ q < sBase + n)) → (¬(cBase + 1 ≤ q ∧ q < cBase + n + 1)) →
        readBit y q = readBit x q) ∧
      ampReadNat y sBase n + (if readBit y (cBase + n) then 2 ^ n else 0) =
        ampReadNat x aBase n + ampReadNat x bBase n := by
    intro n
    induction n with
    | zero =>
      intro _
      have hc00 : readBit x cBase = false := by simpa using hc0 0 (Nat.zero_le _)
      dsimp only
      rw [List.range_zero, List.flatMap_nil, GateCode.classicalRun_nil]
      refine ⟨fun _ _ _ ↦ rfl, ?_⟩
      simp [ampReadNat, hc00]
    | succ n ih =>
      intro hn
      rcases ih (by omega) with ⟨hpres, hsum⟩
      dsimp only
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        GateCode.classicalRun_append]
      set yn := GateCode.classicalRun
        ((List.range n).flatMap fun bit ↦
          (fullAdder5 (aBase + bit) (bBase + bit) (cBase + bit)
            (sBase + bit) (cBase + bit + 1)).flatten) x
      have hnd : [aBase + n, bBase + n, cBase + n, sBase + n, cBase + n + 1].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
          ⟨by omega, by omega⟩, by omega⟩
      have hlt : ∀ w ∈ [aBase + n, bBase + n, cBase + n, sBase + n, cBase + n + 1], w < m := by
        intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; omega
      have hyn_s : readBit yn (sBase + n) = false := by
        rw [hpres (sBase + n) (by omega) (by omega), hs0 n (by omega)]
      have hyn_co : readBit yn (cBase + n + 1) = false := by
        rw [hpres (cBase + n + 1) (by omega) (by omega),
          show cBase + n + 1 = cBase + (n + 1) by omega, hc0 (n + 1) hn]
      have hyn_a : readBit yn (aBase + n) = readBit x (aBase + n) :=
        hpres (aBase + n) (by omega) (by omega)
      have hyn_b : readBit yn (bBase + n) = readBit x (bBase + n) :=
        hpres (bBase + n) (by omega) (by omega)
      have hstep := readBit_classicalRun_fullAdder5 hnd hlt yn hyn_s hyn_co
      refine ⟨fun q hq1 hq2 ↦ ?_, ?_⟩
      · rw [hstep q, ite_eq_right (by omega), ite_eq_right (by omega),
          hpres q (by omega) (by omega)]
      · have hsn : ampReadNat (GateCode.classicalRun
            (fullAdder5 (aBase + n) (bBase + n) (cBase + n) (sBase + n) (cBase + n + 1)).flatten
            yn) sBase n = ampReadNat yn sBase n := by
          unfold ampReadNat
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hb' := Finset.mem_range.mp hb
          rw [hstep (sBase + b),
            ite_eq_right (show sBase + b ≠ sBase + n by omega),
            ite_eq_right (show sBase + b ≠ cBase + n + 1 by omega)]
        unfold ampReadNat
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        change ampReadNat _ sBase n + _ + _ = ampReadNat x aBase n + _ + (ampReadNat x bBase n + _)
        rw [hsn, hstep (sBase + n), ite_eq_left (rfl : sBase + n = sBase + n),
          show cBase + (n + 1) = cBase + n + 1 by omega, hstep (cBase + n + 1),
          ite_eq_right (show cBase + n + 1 ≠ sBase + n by omega),
          ite_eq_left (rfl : cBase + n + 1 = cBase + n + 1), hyn_a, hyn_b]
        have har := fullAdder5_arith (readBit x (aBase + n)) (readBit x (bBase + n))
          (readBit yn (cBase + n))
        have hmul := congrArg (· * 2 ^ n) har
        have hif : ∀ (P : Bool) (k : ℕ),
            (if P = true then 1 else 0) * k = if P = true then k else 0 :=
          fun P k ↦ by cases P <;> simp
        simp only [add_mul, mul_assoc, hif] at hmul
        have h2n : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ, mul_comm]
        have h2if : (if ((readBit x (aBase + n) && readBit x (bBase + n)) ||
            (readBit yn (cBase + n) && (readBit x (aBase + n) ^^ readBit x (bBase + n)))) = true
            then 2 ^ (n + 1) else 0) =
            2 * (if ((readBit x (aBase + n) && readBit x (bBase + n)) ||
            (readBit yn (cBase + n) && (readBit x (aBase + n) ^^ readBit x (bBase + n)))) = true
            then 2 ^ n else 0) := by split_ifs <;> omega
        linarith
  simpa only [rippleAdderLayers, flatten_flatMap_eq] using hind B le_rfl

/-! ### Part 2: Polylog-Depth Binary Adder Tree & `qncAmplify` Construction -/

/-- Number of tree levels `L = ⌈log₂ k⌉`. -/
@[expose] def ampLevels (k : ℕ) : ℕ := Nat.clog 2 k

/-- Bit width `B = ⌈log₂ k⌉ + 1` of every adder-tree register (satisfies `k < 2 ^ B`). -/
@[expose] def ampBits (k : ℕ) : ℕ := ampLevels k + 1

/-- Padded leaf count `N = 2 ^ L ≤ 2 * k`. -/
@[expose] def ampLeaves (k : ℕ) : ℕ := cappedPow2 (2 * k) (ampLevels k)

/-- Start of the adder-tree register bank after wire `0` and `k` copy blocks of width `w`. -/
@[expose] def ampTreeBase (w k : ℕ) : ℕ := 1 + k * w

/-- Wire index of bit `b < B` of register `idx < N` at tree level `r ≤ L`. -/
@[expose] def ampTreeWire (w k r idx b : ℕ) : ℕ :=
  ampTreeBase w k + (r * ampLeaves k + idx) * ampBits k + b

/-- Start of the adder-tree carry bank. -/
@[expose] def ampCarryBase (w k : ℕ) : ℕ :=
  ampTreeBase w k + (ampLevels k + 1) * ampLeaves k * ampBits k

/-- Wire index of carry bit `b ≤ B` of adder `idx < N` at level `r < L`. -/
@[expose] def ampCarryWire (w k r idx b : ℕ) : ℕ :=
  ampCarryBase w k + (r * ampLeaves k + idx) * (ampBits k + 1) + b

/-- Start of the `B`-bit constant `2^B - ℓ` register. -/
@[expose] def ampConstBase (w k : ℕ) : ℕ :=
  ampCarryBase w k + ampLevels k * ampLeaves k * (ampBits k + 1)

/-- Start of the `B`-bit threshold-adder sum register. -/
@[expose] def ampThreshSumBase (w k : ℕ) : ℕ := ampConstBase w k + ampBits k

/-- Start of the `(B + 1)`-bit threshold-adder carry register. -/
@[expose] def ampThreshCarryBase (w k : ℕ) : ℕ := ampThreshSumBase w k + ampBits k

/-- Total register width of `qncAmplify C x k ℓ` for `1 ≤ ℓ ≤ k`. -/
@[expose] def ampWidth (w k : ℕ) : ℕ := ampThreshCarryBase w k + (ampBits k + 1)

lemma ampBits_eq (k : ℕ) : ampBits k = ampLevels k + 1 := rfl

lemma ampTreeBase_eq (w k : ℕ) : ampTreeBase w k = 1 + k * w := rfl

lemma ampTreeWire_eq (w k r idx b : ℕ) :
    ampTreeWire w k r idx b = ampTreeBase w k + (r * ampLeaves k + idx) * ampBits k + b := rfl

lemma ampCarryBase_eq (w k : ℕ) :
    ampCarryBase w k = ampTreeBase w k + (ampLevels k + 1) * ampLeaves k * ampBits k := rfl

lemma ampCarryWire_eq (w k r idx b : ℕ) :
    ampCarryWire w k r idx b =
      ampCarryBase w k + (r * ampLeaves k + idx) * (ampBits k + 1) + b := rfl

lemma ampConstBase_eq (w k : ℕ) :
    ampConstBase w k = ampCarryBase w k + ampLevels k * ampLeaves k * (ampBits k + 1) := rfl

lemma ampThreshSumBase_eq (w k : ℕ) : ampThreshSumBase w k = ampConstBase w k + ampBits k := rfl

lemma ampThreshCarryBase_eq (w k : ℕ) :
    ampThreshCarryBase w k = ampThreshSumBase w k + ampBits k := rfl

lemma ampWidth_eq (w k : ℕ) : ampWidth w k = ampThreshCarryBase w k + (ampBits k + 1) := rfl

/-- Single layer of `NOT` gates initializing `x` into all `k` shifted blocks. -/
@[expose] def ampInitLayer (w k : ℕ) (x : List Bool) : List GateCode :=
  (List.range k).flatMap fun j ↦
    ((List.range w).filter fun i ↦ x.getD i false).map fun i ↦
      (false, 1 + j * w + i, [])

/-- Parallel execution of `C.layers` across `k` disjoint shifted blocks. -/
@[expose] def ampCopiesLayers (C : LayeredCircuit) (k : ℕ) : List (List GateCode) :=
  C.layers.map fun L ↦
    (List.range k).flatMap fun j ↦ L.map (GateCode.shift (1 + j * C.width))

/-- Single layer copying the `k` copy output wires `1 + j * w` into leaf registers `0 .. k - 1`. -/
@[expose] def ampCopyOutLayer (w k : ℕ) : List GateCode :=
  (List.range k).map fun j ↦ (false, ampTreeWire w k 0 j 0, [1 + j * w])

/-- One level `r < L` of the parallel binary adder tree (depth `5 * B`). -/
@[expose] def ampTreeLevelLayers (w k r : ℕ) : List (List GateCode) :=
  let B := ampBits k
  let pairs := cappedPow2 (2 * k) (ampLevels k - 1 - r)
  (List.range (5 * B)).map fun s ↦
    (List.range pairs).flatMap fun idx ↦
      (rippleAdderLayers
        (ampTreeWire w k r (2 * idx) 0)
        (ampTreeWire w k r (2 * idx + 1) 0)
        (ampCarryWire w k r idx 0)
        (ampTreeWire w k (r + 1) idx 0) B).getD s []

/-- Full binary adder tree across levels `0 .. L - 1` (depth `5 * L * B`). -/
@[expose] def ampAdderTreeLayers (w k : ℕ) : List (List GateCode) :=
  (List.range (ampLevels k)).flatMap (ampTreeLevelLayers w k)

/-- Final threshold check (`depth = 5 * B + 2`): loads `2^B - ℓ`, adds to root sum, copies
carry-out to wire `0`. -/
@[expose] def ampThresholdLayers (w k ℓ : ℕ) : List (List GateCode) :=
  let B := ampBits k
  let twoPowB := cappedPow2 (4 * k + 4) B
  let c := twoPowB - ℓ
  let initC : List GateCode :=
    ((List.range B).filter fun b ↦ decide ((c / cappedPow2 (4 * k + 4) b) % 2 = 1)).map fun b ↦
      (false, ampConstBase w k + b, [])
  let addC := rippleAdderLayers
    (ampTreeWire w k (ampLevels k) 0 0)
    (ampConstBase w k)
    (ampThreshCarryBase w k)
    (ampThreshSumBase w k) B
  let copyAns : List GateCode := [(false, 0, [ampThreshCarryBase w k + B])]
  [initC] ++ addC ++ [copyAns]

/-- Polylogarithmic-depth parallel threshold-amplified `LayeredCircuit` on `0`-bit input
accepting with exact probability `binomTail k ℓ (C.acceptProb x)`. -/
@[expose] def qncAmplify (C : LayeredCircuit) (x : List Bool) (k ℓ : ℕ) : LayeredCircuit :=
  if ℓ = 0 then ⟨1, [[(false, 0, [])]]⟩
  else if k < ℓ then ⟨1, []⟩
  else
    { width := ampWidth C.width k
      layers := [ampInitLayer C.width k x] ++ ampCopiesLayers C k ++
        [ampCopyOutLayer C.width k] ++ ampAdderTreeLayers C.width k ++
        ampThresholdLayers C.width k ℓ }

lemma ampInitLayer_eq (w k : ℕ) (x : List Bool) :
    ampInitLayer w k x =
      (List.range k).flatMap fun j ↦
        ((List.range w).filter fun i ↦ x.getD i false).map fun i ↦
          (false, 1 + j * w + i, []) := rfl

lemma ampCopiesLayers_eq (C : LayeredCircuit) (k : ℕ) :
    ampCopiesLayers C k =
      C.layers.map fun L ↦
        (List.range k).flatMap fun j ↦ L.map (GateCode.shift (1 + j * C.width)) := rfl

lemma ampCopyOutLayer_eq (w k : ℕ) :
    ampCopyOutLayer w k =
      (List.range k).map fun j ↦ (false, ampTreeWire w k 0 j 0, [1 + j * w]) := rfl

lemma ampTreeLevelLayers_eq (w k r : ℕ) :
    ampTreeLevelLayers w k r =
      let B := ampBits k; let pairs := cappedPow2 (2 * k) (ampLevels k - 1 - r)
      (List.range (5 * B)).map fun s ↦
        (List.range pairs).flatMap fun idx ↦
          (rippleAdderLayers (ampTreeWire w k r (2 * idx) 0) (ampTreeWire w k r (2 * idx + 1) 0)
            (ampCarryWire w k r idx 0) (ampTreeWire w k (r + 1) idx 0) B).getD s [] := rfl

lemma ampThresholdLayers_eq (w k ℓ : ℕ) :
    ampThresholdLayers w k ℓ =
      let B := ampBits k; let twoPowB := cappedPow2 (4 * k + 4) B; let c := twoPowB - ℓ
      let initC : List GateCode :=
        ((List.range B).filter fun b ↦ decide ((c / cappedPow2 (4 * k + 4) b) % 2 = 1)).map fun b ↦
          (false, ampConstBase w k + b, [])
      let addC := rippleAdderLayers (ampTreeWire w k (ampLevels k) 0 0) (ampConstBase w k)
        (ampThreshCarryBase w k) (ampThreshSumBase w k) B
      let copyAns : List GateCode := [(false, 0, [ampThreshCarryBase w k + B])]
      [initC] ++ addC ++ [copyAns] := rfl

lemma qncAmplify_eq (C : LayeredCircuit) (x : List Bool) (k ℓ : ℕ) :
    qncAmplify C x k ℓ =
      if ℓ = 0 then ⟨1, [[(false, 0, [])]]⟩
      else if k < ℓ then ⟨1, []⟩
      else
        { width := ampWidth C.width k
          layers := [ampInitLayer C.width k x] ++ ampCopiesLayers C k ++
            [ampCopyOutLayer C.width k] ++ ampAdderTreeLayers C.width k ++
            ampThresholdLayers C.width k ℓ } := rfl

/-! ### Part 3: Basic Bounds, Depth, and Well-Formedness of `qncAmplify` -/

/-- For `1 ≤ k`, the padded leaf count `ampLeaves k` equals `2 ^ ampLevels k`. -/
lemma ampLeaves_eq {k : ℕ} (hk : 1 ≤ k) : ampLeaves k = 2 ^ ampLevels k := by
  unfold ampLeaves ampLevels
  rw [cappedPow2_eq, min_eq_right]
  rcases Nat.eq_or_lt_of_le hk with rfl | hgt
  · simp
  · have hpos : 0 < Nat.clog 2 k := Nat.clog_pos (by norm_num) hgt
    have hlt : 2 ^ (Nat.clog 2 k - 1) < k := Nat.pow_lt_of_lt_clog (by omega)
    have hpow : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
      conv_lhs => rw [show Nat.clog 2 k = (Nat.clog 2 k - 1) + 1 by omega, pow_succ, mul_comm]
    omega

/-- For `1 ≤ k`, `k ≤ ampLeaves k`. -/
lemma le_ampLeaves {k : ℕ} (hk : 1 ≤ k) : k ≤ ampLeaves k := by
  rw [ampLeaves_eq hk]
  exact Nat.le_pow_clog (by norm_num) k

/-- For `1 ≤ k`, `cappedPow2 (4 * k + 4) (ampBits k) = 2 ^ ampBits k`. -/
lemma two_pow_ampBits_eq {k : ℕ} (hk : 1 ≤ k) :
    cappedPow2 (4 * k + 4) (ampBits k) = 2 ^ ampBits k := by
  have hL : 2 ^ ampLevels k ≤ 2 * k := by
    rw [← ampLeaves_eq hk]; unfold ampLeaves; rw [cappedPow2_eq]; exact min_le_left _ _
  rw [cappedPow2_eq, min_eq_right]
  unfold ampBits
  rw [pow_succ]
  omega

/-- For `1 ≤ k`, `k < 2 ^ ampBits k`. -/
lemma k_lt_two_pow_ampBits {k : ℕ} (_hk : 1 ≤ k) : k < 2 ^ ampBits k := by
  have h1 : k ≤ 2 ^ ampLevels k := Nat.le_pow_clog (by norm_num) k
  have h2 : 1 ≤ 2 ^ ampLevels k := Nat.one_le_pow _ _ (by norm_num)
  unfold ampBits; rw [pow_succ]; omega

theorem depth_qncAmplify_le (C : LayeredCircuit) (x : List Bool) (k ℓ : ℕ) :
    (qncAmplify C x k ℓ).depth ≤ C.depth + 20 * (Nat.clog 2 (k + 2)) ^ 2 + 20 := by
  unfold qncAmplify
  split_ifs with h0 hk
  · simp [LayeredCircuit.depth_eq]
  · simp [LayeredCircuit.depth_eq]
  · rw [LayeredCircuit.depth_eq, LayeredCircuit.depth_eq]
    simp only [List.length_append, List.length_cons, List.length_nil,
      ampCopiesLayers, List.length_map, ampAdderTreeLayers, List.length_flatMap,
      ampTreeLevelLayers, List.length_range, ampThresholdLayers, rippleAdderLayers,
      fullAdder5, List.map_const', List.sum_replicate, smul_eq_mul]
    unfold ampBits
    set L := ampLevels k
    have hLle : L ≤ Nat.clog 2 (k + 2) := Nat.clog_mono_right 2 (by omega)
    have hL1 : 1 ≤ Nat.clog 2 (k + 2) := Nat.clog_pos (by norm_num) (by omega)
    have hsq : L * (5 * (L + 1)) + 5 * (L + 1) ≤ 20 * (Nat.clog 2 (k + 2)) ^ 2 + 16 := by
      nlinarith
    omega

private lemma mem_gateCodeWires_fullAdder5_getD {a b ci s co step : ℕ} {g : GateCode}
    (hg : g ∈ (fullAdder5 a b ci s co).getD step []) {w : ℕ} (hw : w ∈ gateCodeWires g) :
    w ∈ [a, b, ci, s, co] := by
  rcases step with _ | _ | _ | _ | _ | step <;>
    simp only [fullAdder5, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
      List.mem_singleton, List.not_mem_nil] at hg <;>
    (subst hg; simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢;
      tauto)

/-- Wire support of layer `s` of `rippleAdderLayers`. -/
lemma mem_gateCodeWires_rippleAdder_getD {aBase bBase cBase sBase B s : ℕ}
    {g : GateCode}
    (hg : g ∈ (rippleAdderLayers aBase bBase cBase sBase B).getD s [])
    {w : ℕ} (hw : w ∈ gateCodeWires g) :
    (aBase ≤ w ∧ w < aBase + B) ∨ (bBase ≤ w ∧ w < bBase + B) ∨
    (cBase ≤ w ∧ w < cBase + B + 1) ∨ (sBase ≤ w ∧ w < sBase + B) := by
  have hmem : ∃ L ∈ rippleAdderLayers aBase bBase cBase sBase B, g ∈ L := by
    by_cases hs : s < (rippleAdderLayers aBase bBase cBase sBase B).length
    · rw [List.getD_eq_getElem _ _ hs] at hg
      exact ⟨_, List.getElem_mem hs, hg⟩
    · rw [List.getD_eq_default _ _ (not_lt.mp hs)] at hg; simp at hg
  obtain ⟨L, hL, hgL⟩ := hmem
  obtain ⟨bit, hbit, hL'⟩ := List.mem_flatMap.mp hL
  have hbit' := List.mem_range.mp hbit
  obtain ⟨step, hstep, rfl⟩ := List.mem_iff_getElem.mp hL'
  rw [← List.getD_eq_getElem _ [] hstep] at hgL
  have hm := mem_gateCodeWires_fullAdder5_getD hgL hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  omega

private lemma wellFormedGateLayer_rippleAdder_getD {m aBase bBase cBase sBase B s : ℕ}
    (ha : aBase + B ≤ m) (hb : bBase + B ≤ m) (hc : cBase + B + 1 ≤ m) (hs : sBase + B ≤ m)
    (hab : aBase + B ≤ bBase ∨ bBase + B ≤ aBase)
    (hac : aBase + B ≤ cBase ∨ cBase + B + 1 ≤ aBase)
    (has : aBase + B ≤ sBase ∨ sBase + B ≤ aBase)
    (hbc : bBase + B ≤ cBase ∨ cBase + B + 1 ≤ bBase)
    (hbs : bBase + B ≤ sBase ∨ sBase + B ≤ bBase)
    (hcs : cBase + B + 1 ≤ sBase ∨ sBase + B ≤ cBase) :
    WellFormedGateLayer m ((rippleAdderLayers aBase bBase cBase sBase B).getD s []) := by
  by_cases hs' : s < (rippleAdderLayers aBase bBase cBase sBase B).length
  · rw [List.getD_eq_getElem _ _ hs']
    have hL := List.getElem_mem hs'
    obtain ⟨bit, hbit, hL'⟩ := List.mem_flatMap.mp hL
    have hbit' := List.mem_range.mp hbit
    obtain ⟨step, hstep, hstep_eq⟩ := List.mem_iff_getElem.mp hL'
    rw [← hstep_eq, ← List.getD_eq_getElem _ [] hstep]
    exact wellFormedGateLayer_fullAdder5_getD
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
          ⟨by omega, by omega⟩, by omega⟩)
      (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; omega)
  · rw [List.getD_eq_default _ _ (not_lt.mp hs'), wellFormedGateLayer_iff]
    simp

/-- Every tree-register wire lies strictly below `ampCarryBase w k`. -/
lemma ampTreeWire_le_carryBase {w k r idx b : ℕ} (hr : r ≤ ampLevels k)
    (hidx : idx < ampLeaves k) (hb : b < ampBits k) :
    ampTreeWire w k r idx b + 1 ≤ ampCarryBase w k := by
  simp only [ampTreeWire, ampCarryBase]
  have h1 : r * ampLeaves k + idx + 1 ≤ (ampLevels k + 1) * ampLeaves k := by
    have : (r + 1) * ampLeaves k ≤ (ampLevels k + 1) * ampLeaves k :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h2 : (r * ampLeaves k + idx) * ampBits k + b + 1 ≤
      (r * ampLeaves k + idx + 1) * ampBits k := by nlinarith
  have h3 : (r * ampLeaves k + idx + 1) * ampBits k ≤
      (ampLevels k + 1) * ampLeaves k * ampBits k := Nat.mul_le_mul_right _ h1
  omega

/-- Every carry wire lies strictly below `ampConstBase w k`. -/
lemma ampCarryWire_le_constBase {w k r idx b : ℕ} (hr : r < ampLevels k)
    (hidx : idx < ampLeaves k) (hb : b ≤ ampBits k) :
    ampCarryWire w k r idx b + 1 ≤ ampConstBase w k := by
  simp only [ampCarryWire, ampConstBase]
  have h1 : r * ampLeaves k + idx + 1 ≤ ampLevels k * ampLeaves k := by
    have : (r + 1) * ampLeaves k ≤ ampLevels k * ampLeaves k :=
      Nat.mul_le_mul_right _ hr
    nlinarith
  have h2 : (r * ampLeaves k + idx) * (ampBits k + 1) + b + 1 ≤
      (r * ampLeaves k + idx + 1) * (ampBits k + 1) := by nlinarith
  have h3 : (r * ampLeaves k + idx + 1) * (ampBits k + 1) ≤
      ampLevels k * ampLeaves k * (ampBits k + 1) := Nat.mul_le_mul_right _ h1
  omega

/-- `ampCarryBase w k < ampWidth w k`. -/
lemma ampCarryBase_lt_width (w k : ℕ) : ampCarryBase w k < ampWidth w k := by
  simp only [ampWidth, ampThreshCarryBase, ampThreshSumBase, ampConstBase]; omega

/-- `ampConstBase w k < ampWidth w k`. -/
lemma ampConstBase_lt_width (w k : ℕ) : ampConstBase w k < ampWidth w k := by
  simp only [ampWidth, ampThreshCarryBase, ampThreshSumBase]; omega

/-- Number of adder pairs at level `r < ampLevels k` equals `2 ^ (ampLevels k - 1 - r)`. -/
lemma ampTreePairs_eq {k r : ℕ} (hk : 1 ≤ k) (hr : r < ampLevels k) :
    cappedPow2 (2 * k) (ampLevels k - 1 - r) = 2 ^ (ampLevels k - 1 - r) := by
  have hL : 2 ^ ampLevels k ≤ 2 * k := by
    rw [← ampLeaves_eq hk]; unfold ampLeaves; rw [cappedPow2_eq]; exact min_le_left _ _
  have hle : 2 ^ (ampLevels k - 1 - r) ≤ 2 ^ ampLevels k :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [cappedPow2_eq, min_eq_right (by omega)]

/-- Twice the number of adder pairs at level `r < ampLevels k` is at most `ampLeaves k`. -/
lemma ampTreePairs_mul_two_le {k r : ℕ} (hk : 1 ≤ k) (hr : r < ampLevels k) :
    2 * cappedPow2 (2 * k) (ampLevels k - 1 - r) ≤ ampLeaves k := by
  rw [ampTreePairs_eq hk hr, ampLeaves_eq hk]
  have h1 : 2 * 2 ^ (ampLevels k - 1 - r) = 2 ^ (ampLevels k - r) := by
    rw [show ampLevels k - r = (ampLevels k - 1 - r) + 1 by omega, pow_succ, mul_comm]
  rw [h1]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `qncAmplify C x k ℓ` is well-formed on `0`-bit inputs for any well-formed `C`. -/
theorem wellFormed_qncAmplify {C : LayeredCircuit} {x : List Bool}
    (hC : C.WellFormed x.length) (k ℓ : ℕ) :
    (qncAmplify C x k ℓ).WellFormed 0 := by
  have hwf := (LayeredCircuit.wellFormed_iff _ _).mp hC
  unfold qncAmplify
  split_ifs with h0 hk
  · rw [LayeredCircuit.wellFormed_iff]
    refine ⟨Nat.zero_le _, Nat.zero_lt_one, fun L hL ↦ ?_⟩
    rw [List.mem_singleton.mp hL, wellFormedGateLayer_iff]
    simp [GateCode.WellFormed, gateCodeWires_eq]
  · rw [LayeredCircuit.wellFormed_iff]
    exact ⟨Nat.zero_le _, Nat.zero_lt_one, by simp⟩
  · have hk1 : 1 ≤ k := by omega
    have hwpos : 0 < C.width := hwf.2.1
    have hWpos : 0 < ampWidth C.width k := by
      simp only [ampWidth, ampThreshCarryBase, ampThreshSumBase, ampConstBase, ampCarryBase,
        ampTreeBase]; omega
    rw [LayeredCircuit.wellFormed_iff]
    dsimp only
    refine ⟨Nat.zero_le _, hWpos, fun L hL ↦ ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hL
    rcases hL with (((rfl | hL) | rfl) | hL) | hL
    · -- `ampInitLayer`
      refine wellFormedGateLayer_flatMap_range _ (fun j hj ↦ ?_)
        (fun j₁ hj₁ j₂ hj₂ hne g₁ hg₁ g₂ hg₂ w hw₁ hw₂ ↦ ?_)
      · rw [wellFormedGateLayer_iff]
        refine ⟨fun g hg ↦ ?_, ?_⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
          have hi' := List.mem_range.mp (List.mem_filter.mp hi).1
          have h1 : 1 + j * C.width + i < ampTreeBase C.width k := by
            simp only [ampTreeBase]
            have : (j + 1) * C.width ≤ k * C.width := Nat.mul_le_mul_right _ hj
            nlinarith
          have h2 : ampTreeBase C.width k ≤ ampWidth C.width k := by
            simp only [ampWidth, ampThreshCarryBase, ampThreshSumBase, ampConstBase, ampCarryBase]
            omega
          exact ⟨by simp, by simp, fun w hw ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; omega⟩
        · rw [List.flatMap_map]
          have hmap : (((List.range C.width).filter fun i ↦ x.getD i false).flatMap
              fun i ↦ gateCodeWires (false, 1 + j * C.width + i, [])) =
              ((List.range C.width).filter fun i ↦ x.getD i false).map
                fun i ↦ 1 + j * C.width + i := by
            induction ((List.range C.width).filter fun i ↦ x.getD i false) with
            | nil => rfl
            | cons a l ih => rw [List.flatMap_cons, List.map_cons, ih, gateCodeWires_eq]; rfl
          rw [hmap]
          exact ((List.nodup_range).filter _).map fun a b hab ↦ by omega
      · obtain ⟨i₁, hi₁, rfl⟩ := List.mem_map.mp hg₁
        obtain ⟨i₂, hi₂, rfl⟩ := List.mem_map.mp hg₂
        have hi₁' := List.mem_range.mp (List.mem_filter.mp hi₁).1
        have hi₂' := List.mem_range.mp (List.mem_filter.mp hi₂).1
        simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
        have hsum : i₁ + j₁ * C.width = i₂ + j₂ * C.width := by omega
        exact hne (nat_div_mod_inj hi₁' hi₂' hsum).2
    · -- `ampCopiesLayers`
      obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
      have hwf0 := (wellFormedGateLayer_iff _ _).mp (hwf.2.2 L₀ hL₀)
      refine wellFormedGateLayer_flatMap_range _ (fun j hj ↦ ?_)
        (fun j₁ hj₁ j₂ hj₂ hne g₁ hg₁ g₂ hg₂ w hw₁ hw₂ ↦ ?_)
      · rw [wellFormedGateLayer_iff]
        have hle : 1 + j * C.width + C.width ≤ ampWidth C.width k := by
          have hmul : (j + 1) * C.width ≤ k * C.width := Nat.mul_le_mul_right _ hj
          have h1 : ampTreeBase C.width k ≤ ampWidth C.width k := by
            simp only [ampWidth, ampThreshCarryBase, ampThreshSumBase, ampConstBase, ampCarryBase]
            omega
          simp only [ampTreeBase] at h1; nlinarith
        refine ⟨fun g hg ↦ ?_, ?_⟩
        · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
          exact GateCode.WellFormed.shift hle (hwf0.1 g₀ hg₀)
        · rw [List.flatMap_map]
          have hfeq : ∀ xs : List GateCode,
              (xs.flatMap fun g ↦ gateCodeWires (g.shift (1 + j * C.width))) =
              (xs.flatMap gateCodeWires).map (· + (1 + j * C.width)) := fun xs ↦ by
            induction xs with
            | nil => rfl
            | cons g gs ih =>
              rcases g with ⟨b, t, cs⟩
              rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih, GateCode.shift,
                gateCodeWires_eq, gateCodeWires_eq]
              rfl
          rw [hfeq L₀]
          exact hwf0.2.map fun a b hab ↦ by omega
      · obtain ⟨g₁₀, hg₁₀, rfl⟩ := List.mem_map.mp hg₁
        obtain ⟨g₂₀, hg₂₀, rfl⟩ := List.mem_map.mp hg₂
        have hmem_shift : ∀ {g : GateCode} {o w : ℕ}, g.WellFormed C.width →
            w ∈ gateCodeWires (g.shift o) → o ≤ w ∧ w < o + C.width := by
          intro g o w hgw hw
          rcases g with ⟨_ | _, t, cs⟩
          · simp only [GateCode.shift, gateCodeWires_eq, List.mem_cons, List.mem_map] at hw
            rcases hw with rfl | ⟨c, hc, rfl⟩
            · have := hgw.2.2 t (List.mem_cons_self ..); omega
            · have := hgw.2.2 c (List.mem_cons_of_mem _ hc); omega
          · simp only [GateCode.shift, gateCodeWires_eq, hgw.2, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hw
            have := hgw.1; omega
        have hb₁ := hmem_shift (hwf0.1 g₁₀ hg₁₀) hw₁
        have hb₂ := hmem_shift (hwf0.1 g₂₀ hg₂₀) hw₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (j₁ + 1) * C.width ≤ j₂ * C.width := Nat.mul_le_mul_right _ hlt
          nlinarith
        · have : (j₂ + 1) * C.width ≤ j₁ * C.width := Nat.mul_le_mul_right _ hgt
          nlinarith
    · -- `ampCopyOutLayer`
      rw [wellFormedGateLayer_iff]
      refine ⟨fun g hg ↦ ?_, ?_⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
        have hj' := List.mem_range.mp hj
        have h1 : 1 + j * C.width < ampTreeBase C.width k := by
          simp only [ampTreeBase]
          have : (j + 1) * C.width ≤ k * C.width := Nat.mul_le_mul_right _ hj'
          nlinarith
        have h2 : ampTreeWire C.width k 0 j 0 < ampWidth C.width k :=
          lt_of_lt_of_le (ampTreeWire_le_carryBase (Nat.zero_le _)
            (lt_of_lt_of_le hj' (le_ampLeaves hk1)) (by unfold ampBits; omega))
            (ampCarryBase_lt_width C.width k).le
        have h3 : ampTreeBase C.width k ≤ ampTreeWire C.width k 0 j 0 := by
          simp only [ampTreeWire]; omega
        refine ⟨by simp, by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
            or_false, List.nodup_nil, not_false_eq_true, and_true]; omega, fun w hw ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        have htb : ampTreeBase C.width k < ampWidth C.width k := by
          have := ampCarryBase_lt_width C.width k; simp only [ampCarryBase] at this; omega
        rcases hw with rfl | rfl <;> omega
      · rw [ampCopyOutLayer, List.flatMap_map]
        have hpair : ∀ n ≤ k,
            ((List.range n).flatMap fun j ↦
              gateCodeWires (false, ampTreeWire C.width k 0 j 0, [1 + j * C.width])).Nodup := by
          intro n hn
          induction n with
          | zero => simp
          | succ n ih =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
            have h1 : 1 + n * C.width < ampTreeBase C.width k := by
              simp only [ampTreeBase]
              have : (n + 1) * C.width ≤ k * C.width := Nat.mul_le_mul_right _ (by omega)
              nlinarith
            have h2 : ampTreeBase C.width k ≤ ampTreeWire C.width k 0 n 0 := by
              simp only [ampTreeWire]; omega
            refine ⟨ih (by omega), by simp only [gateCodeWires_eq, List.nodup_cons, List.mem_cons,
                List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]; omega,
              fun a ha b hb hab ↦ ?_⟩
            subst hab
            obtain ⟨j, hj, ha'⟩ := List.mem_flatMap.mp ha
            have hj' := List.mem_range.mp hj
            simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at ha' hb
            have hja : 1 + j * C.width < ampTreeBase C.width k := by
              simp only [ampTreeBase]
              have : (j + 1) * C.width ≤ k * C.width := Nat.mul_le_mul_right _ (by omega)
              nlinarith
            have hjb : ampTreeBase C.width k ≤ ampTreeWire C.width k 0 j 0 := by
              simp only [ampTreeWire]; omega
            rcases ha' with rfl | rfl <;> rcases hb with hb | hb
            · simp only [ampTreeWire, zero_mul, zero_add, add_zero] at hb
              have hBpos : 0 < ampBits k := by unfold ampBits; omega
              have := Nat.eq_of_mul_eq_mul_right hBpos (by omega : j * ampBits k = n * ampBits k)
              omega
            · omega
            · omega
            · have := Nat.eq_of_mul_eq_mul_right hwpos (by omega : j * C.width = n * C.width)
              omega
        exact hpair k le_rfl
    · -- `ampAdderTreeLayers`
      obtain ⟨r, hr, hL⟩ := List.mem_flatMap.mp hL
      have hr' := List.mem_range.mp hr
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hL
      have hpairs := ampTreePairs_mul_two_le hk1 hr'
      have hBpos : 0 < ampBits k := by unfold ampBits; omega
      refine wellFormedGateLayer_flatMap_range _ (fun idx hidx ↦ ?_)
        (fun i₁ hi₁ i₂ hi₂ hne g₁ hg₁ g₂ hg₂ w hw₁ hw₂ ↦ ?_)
      · have h2i0 : 2 * idx < ampLeaves k := by omega
        have h2i1 : 2 * idx + 1 < ampLeaves k := by omega
        have hiN : idx < ampLeaves k := by omega
        have ha : ampTreeWire C.width k r (2 * idx) 0 + ampBits k ≤ ampWidth C.width k := by
          have h1 := ampTreeWire_le_carryBase (w := C.width) (k := k) (r := r) (by omega) h2i0
            (b := ampBits k - 1) (by omega)
          have h2 := ampCarryBase_lt_width C.width k
          simp only [ampTreeWire] at h1 ⊢; omega
        have hb : ampTreeWire C.width k r (2 * idx + 1) 0 + ampBits k ≤ ampWidth C.width k := by
          have h1 := ampTreeWire_le_carryBase (w := C.width) (k := k) (r := r) (by omega) h2i1
            (b := ampBits k - 1) (by omega)
          have h2 := ampCarryBase_lt_width C.width k
          simp only [ampTreeWire] at h1 ⊢; omega
        have hs : ampTreeWire C.width k (r + 1) idx 0 + ampBits k ≤ ampWidth C.width k := by
          have h1 := ampTreeWire_le_carryBase (w := C.width) (k := k) (r := r + 1) (by omega) hiN
            (b := ampBits k - 1) (by omega)
          have h2 := ampCarryBase_lt_width C.width k
          simp only [ampTreeWire] at h1 ⊢; omega
        have hc : ampCarryWire C.width k r idx 0 + ampBits k + 1 ≤ ampWidth C.width k := by
          have h1 := ampCarryWire_le_constBase (w := C.width) (k := k) hr' hiN
            (b := ampBits k) le_rfl
          have h2 := ampConstBase_lt_width C.width k
          simp only [ampCarryWire] at h1 ⊢; omega
        have hsep_ab : ampTreeWire C.width k r (2 * idx) 0 + ampBits k ≤
            ampTreeWire C.width k r (2 * idx + 1) 0 := by
          simp only [ampTreeWire]; nlinarith
        have hsep_bs : ampTreeWire C.width k r (2 * idx + 1) 0 + ampBits k ≤
            ampTreeWire C.width k (r + 1) idx 0 := by
          simp only [ampTreeWire]
          have : r * ampLeaves k + (2 * idx + 1) + 1 ≤ (r + 1) * ampLeaves k + idx := by nlinarith
          have : (r * ampLeaves k + (2 * idx + 1) + 1) * ampBits k ≤
              ((r + 1) * ampLeaves k + idx) * ampBits k := Nat.mul_le_mul_right _ this
          nlinarith
        have hsep_sc : ampTreeWire C.width k (r + 1) idx 0 + ampBits k ≤
            ampCarryWire C.width k r idx 0 := by
          have h1 := ampTreeWire_le_carryBase (w := C.width) (k := k) (r := r + 1) (by omega) hiN
            (b := ampBits k - 1) (by omega)
          simp only [ampTreeWire, ampCarryWire] at h1 ⊢; omega
        exact wellFormedGateLayer_rippleAdder_getD ha hb hc hs
          (Or.inl hsep_ab) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl hsep_bs) (Or.inr hsep_sc)
      · have h1 := mem_gateCodeWires_rippleAdder_getD hg₁ hw₁
        have h2 := mem_gateCodeWires_rippleAdder_getD hg₂ hw₂
        have hTree_disj : ∀ r₁ j₁ r₂ j₂, j₁ < ampLeaves k → j₂ < ampLeaves k →
            (r₁ ≠ r₂ ∨ j₁ ≠ j₂) →
            ¬(ampTreeWire C.width k r₁ j₁ 0 ≤ w ∧ w < ampTreeWire C.width k r₁ j₁ 0 + ampBits k ∧
              ampTreeWire C.width k r₂ j₂ 0 ≤ w ∧
                w < ampTreeWire C.width k r₂ j₂ 0 + ampBits k) := by
          intro r₁ j₁ r₂ j₂ hj₁ hj₂ hne' ⟨ha1, ha2, hb1, hb2⟩
          simp only [ampTreeWire, add_zero] at ha1 ha2 hb1 hb2
          have heq_slot : r₁ * ampLeaves k + j₁ = r₂ * ampLeaves k + j₂ := by
            by_contra hns
            rcases lt_or_gt_of_ne hns with hlt | hgt
            · have : (r₁ * ampLeaves k + j₁ + 1) * ampBits k ≤
                  (r₂ * ampLeaves k + j₂) * ampBits k := Nat.mul_le_mul_right _ hlt
              nlinarith
            · have : (r₂ * ampLeaves k + j₂ + 1) * ampBits k ≤
                  (r₁ * ampLeaves k + j₁) * ampBits k := Nat.mul_le_mul_right _ hgt
              nlinarith
          have heq' : j₁ + r₁ * ampLeaves k = j₂ + r₂ * ampLeaves k := by omega
          have hdm := nat_div_mod_inj hj₁ hj₂ heq'
          rcases hne' with h | h
          · exact h hdm.2
          · exact h hdm.1
        have hCarry_disj : ∀ j₁ j₂, j₁ ≠ j₂ →
            ¬(ampCarryWire C.width k r j₁ 0 ≤ w ∧
                w < ampCarryWire C.width k r j₁ 0 + ampBits k + 1 ∧
              ampCarryWire C.width k r j₂ 0 ≤ w ∧
                w < ampCarryWire C.width k r j₂ 0 + ampBits k + 1) := by
          intro j₁ j₂ hne' ⟨ha1, ha2, hb1, hb2⟩
          simp only [ampCarryWire, add_zero] at ha1 ha2 hb1 hb2
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · have : (r * ampLeaves k + j₁ + 1) * (ampBits k + 1) ≤
                (r * ampLeaves k + j₂) * (ampBits k + 1) := Nat.mul_le_mul_right _ (by omega)
            nlinarith
          · have : (r * ampLeaves k + j₂ + 1) * (ampBits k + 1) ≤
                (r * ampLeaves k + j₁) * (ampBits k + 1) := Nat.mul_le_mul_right _ (by omega)
            nlinarith
        have hTC : ∀ r₁ j₁, r₁ ≤ ampLevels k → j₁ < ampLeaves k →
            ampTreeWire C.width k r₁ j₁ 0 + ampBits k ≤ ampCarryBase C.width k := by
          intro r₁ j₁ hr₁ hj₁
          have h1' := ampTreeWire_le_carryBase (w := C.width) (k := k) hr₁ hj₁
            (b := ampBits k - 1) (by omega)
          simp only [ampTreeWire] at h1' ⊢; omega
        have hCge : ∀ j₁, ampCarryBase C.width k ≤ ampCarryWire C.width k r j₁ 0 := fun j₁ ↦ by
          simp only [ampCarryWire]; omega
        have hle_r : r ≤ ampLevels k := hr'.le
        have hle_r1 : r + 1 ≤ ampLevels k := hr'
        have h2i1_lt : 2 * i₁ < ampLeaves k := by omega
        have h2i1p_lt : 2 * i₁ + 1 < ampLeaves k := by omega
        have hi1_lt : i₁ < ampLeaves k := by omega
        have h2i2_lt : 2 * i₂ < ampLeaves k := by omega
        have h2i2p_lt : 2 * i₂ + 1 < ampLeaves k := by omega
        have hi2_lt : i₂ < ampLeaves k := by omega
        have hne_2 : 2 * i₁ ≠ 2 * i₂ := by omega
        have hne_2a : 2 * i₁ ≠ 2 * i₂ + 1 := by omega
        have hne_2b : 2 * i₁ + 1 ≠ 2 * i₂ := by omega
        have hne_2c : 2 * i₁ + 1 ≠ 2 * i₂ + 1 := by omega
        have hne_r : r ≠ r + 1 := Nat.ne_of_lt (Nat.lt_succ_self r)
        have hne_r' : r + 1 ≠ r := hne_r.symm
        clear hwf hk1 h0 hk hwpos hg₁ hg₂ hw₁ hw₂ hpairs hBpos hr hi₁ hi₂
        rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2
        · exact hTree_disj r (2 * i₁) r (2 * i₂) h2i1_lt h2i2_lt (Or.inr hne_2)
            ⟨h1.1, h1.2, h2.1, h2.2⟩
        · exact hTree_disj r (2 * i₁) r (2 * i₂ + 1) h2i1_lt h2i2p_lt (Or.inr hne_2a)
            ⟨h1.1, h1.2, h2.1, h2.2⟩
        · have := hTC r (2 * i₁) hle_r h2i1_lt; have := hCge i₂; omega
        · exact hTree_disj r (2 * i₁) (r + 1) i₂ h2i1_lt hi2_lt (Or.inl hne_r)
            ⟨h1.1, h1.2, h2.1, h2.2⟩
        · exact hTree_disj r (2 * i₁ + 1) r (2 * i₂) h2i1p_lt h2i2_lt (Or.inr hne_2b)
            ⟨h1.1, h1.2, h2.1, h2.2⟩
        · exact hTree_disj r (2 * i₁ + 1) r (2 * i₂ + 1) h2i1p_lt h2i2p_lt (Or.inr hne_2c)
            ⟨h1.1, h1.2, h2.1, h2.2⟩
        · have := hTC r (2 * i₁ + 1) hle_r h2i1p_lt; have := hCge i₂; omega
        · exact hTree_disj r (2 * i₁ + 1) (r + 1) i₂ h2i1p_lt hi2_lt (Or.inl hne_r)
            ⟨h1.1, h1.2, h2.1, h2.2⟩
        · have := hTC r (2 * i₂) hle_r h2i2_lt; have := hCge i₁; omega
        · have := hTC r (2 * i₂ + 1) hle_r h2i2p_lt; have := hCge i₁; omega
        · exact hCarry_disj i₁ i₂ hne ⟨h1.1, h1.2, h2.1, h2.2⟩
        · have := hTC (r + 1) i₂ hle_r1 hi2_lt; have := hCge i₁; omega
        · exact hTree_disj (r + 1) i₁ r (2 * i₂) hi1_lt h2i2_lt (Or.inl hne_r')
            ⟨h1.1, h1.2, h2.1, h2.2⟩
        · exact hTree_disj (r + 1) i₁ r (2 * i₂ + 1) hi1_lt h2i2p_lt (Or.inl hne_r')
            ⟨h1.1, h1.2, h2.1, h2.2⟩
        · have := hTC (r + 1) i₁ hle_r1 hi1_lt; have := hCge i₂; omega
        · exact hTree_disj (r + 1) i₁ (r + 1) i₂ hi1_lt hi2_lt (Or.inr hne)
            ⟨h1.1, h1.2, h2.1, h2.2⟩
    · -- `ampThresholdLayers`
      simp only [ampThresholdLayers, List.mem_append, List.mem_singleton] at hL
      rcases hL with (rfl | hL) | rfl
      · rw [wellFormedGateLayer_iff]
        refine ⟨fun g hg ↦ ?_, ?_⟩
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
          have hb' := List.mem_range.mp (List.mem_filter.mp hb).1
          exact ⟨by simp, by simp, fun w hw ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            simp only [ampWidth, ampThreshCarryBase, ampThreshSumBase]; omega⟩
        · rw [List.flatMap_map]
          have hmap : ∀ l : List ℕ, (l.flatMap fun b ↦
              gateCodeWires (false, ampConstBase C.width k + b, [])) =
              l.map fun b ↦ ampConstBase C.width k + b := fun l ↦ by
            induction l with
            | nil => rfl
            | cons a l ih => rw [List.flatMap_cons, List.map_cons, ih, gateCodeWires_eq]; rfl
          rw [hmap]
          exact ((List.nodup_range).filter _).map fun a b hab ↦ by omega
      · obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hL
        rw [← List.getD_eq_getElem _ [] hs]
        have hBpos : 0 < ampBits k := by unfold ampBits; omega
        have hNpos : 0 < ampLeaves k := lt_of_lt_of_le hk1 (le_ampLeaves hk1)
        have hroot_le : ampTreeWire C.width k (ampLevels k) 0 0 + ampBits k ≤
            ampConstBase C.width k := by
          have := ampTreeWire_le_carryBase (w := C.width) (k := k) le_rfl hNpos
            (b := ampBits k - 1) (by omega)
          simp only [ampTreeWire, ampConstBase] at this ⊢; omega
        exact wellFormedGateLayer_rippleAdder_getD
          (by simp only [ampWidth, ampThreshCarryBase, ampThreshSumBase]; omega)
          (by simp only [ampWidth, ampThreshCarryBase, ampThreshSumBase]; omega)
          (by simp only [ampWidth, ampThreshCarryBase]; omega)
          (by simp only [ampWidth, ampThreshCarryBase, ampThreshSumBase]; omega)
          (Or.inl hroot_le)
          (Or.inl (by simp only [ampThreshCarryBase, ampThreshSumBase]; omega))
          (Or.inl (by simp only [ampThreshSumBase]; omega))
          (Or.inl (by simp only [ampThreshCarryBase, ampThreshSumBase]; omega))
          (Or.inl (by simp only [ampThreshSumBase]; omega))
          (Or.inr (by simp only [ampThreshCarryBase]; omega))
      · rw [wellFormedGateLayer_iff]
        have h1 : 0 < ampThreshCarryBase C.width k + ampBits k := by
          simp only [ampThreshCarryBase, ampThreshSumBase, ampConstBase, ampCarryBase, ampTreeBase]
          omega
        have h2 : ampThreshCarryBase C.width k + ampBits k < ampWidth C.width k := by
          simp only [ampWidth]; omega
        refine ⟨fun g hg ↦ ?_, ?_⟩
        · rw [List.mem_singleton.mp hg]
          refine ⟨by simp, by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
              or_false, List.nodup_nil, not_false_eq_true, and_true]; omega, fun w hw ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> omega
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, gateCodeWires_eq,
            List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
            not_false_eq_true, and_true]; omega


/-! ### Part 5: Polynomial-Time Computability of `qncAmplify` -/

private lemma computableInPolyTime_fullAdder5 {α : Type} {enc : α ↪ List Bool}
    {a b ci s co : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hci : ComputableInPolyTime ci enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary)
    (hco : ComputableInPolyTime co enc encUnary) :
    ComputableInPolyTime (fun x ↦ fullAdder5 (a x) (b x) (ci x) (s x) (co x))
      enc (encList (encList encGateCode)) := by
  let g1 : α → List GateCode := fun x ↦ [(false, s x, [a x])]
  let g2 : α → List GateCode := fun x ↦ [(false, s x, [b x])]
  let g3 : α → List GateCode := fun x ↦ [(false, co x, [a x, b x])]
  let g4 : α → List GateCode := fun x ↦ [(false, co x, [ci x, s x])]
  let g5 : α → List GateCode := fun x ↦ [(false, s x, [ci x])]
  have hg1 : ComputableInPolyTime g1 enc (encList encGateCode) := by fun_prop
  have hg2 : ComputableInPolyTime g2 enc (encList encGateCode) := by fun_prop
  have hg3 : ComputableInPolyTime g3 enc (encList encGateCode) := by fun_prop
  have hg4 : ComputableInPolyTime g4 enc (encList encGateCode) := by fun_prop
  have hg5 : ComputableInPolyTime g5 enc (encList encGateCode) := by fun_prop
  exact ComputableInPolyTime.cons' hg1
    (ComputableInPolyTime.cons' hg2
      (ComputableInPolyTime.cons' hg3
        (ComputableInPolyTime.cons' hg4
          (ComputableInPolyTime.cons' hg5 (ComputableInPolyTime.const [])))))

private lemma computableInPolyTime_rippleAdderLayers {α : Type} {enc : α ↪ List Bool}
    {aBase bBase cBase sBase B : α → ℕ}
    (ha : ComputableInPolyTime aBase enc encUnary)
    (hb : ComputableInPolyTime bBase enc encUnary)
    (hc : ComputableInPolyTime cBase enc encUnary)
    (hs : ComputableInPolyTime sBase enc encUnary)
    (hB : ComputableInPolyTime B enc encUnary) :
    ComputableInPolyTime
      (fun x ↦ rippleAdderLayers (aBase x) (bBase x) (cBase x) (sBase x) (B x))
      enc (encList (encList encGateCode)) := by
  have hbody : ComputableInPolyTime
      (fun p : α × ℕ ↦ fullAdder5 (aBase p.1 + p.2) (bBase p.1 + p.2) (cBase p.1 + p.2)
        (sBase p.1 + p.2) (cBase p.1 + p.2 + 1))
      (encPair enc encUnary) (encList (encList encGateCode)) := by
    have h1 : ComputableInPolyTime (fun p : α × ℕ ↦ p.1) (encPair enc encUnary) enc :=
      ComputableInPolyTime.id'.fst'
    have h2 : ComputableInPolyTime (fun p : α × ℕ ↦ p.2) (encPair enc encUnary) encUnary :=
      ComputableInPolyTime.id'.snd'
    exact computableInPolyTime_fullAdder5
      (ComputableInPolyTime.unary_add' (ha.comp h1) h2)
      (ComputableInPolyTime.unary_add' (hb.comp h1) h2)
      (ComputableInPolyTime.unary_add' (hc.comp h1) h2)
      (ComputableInPolyTime.unary_add' (hs.comp h1) h2)
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (hc.comp h1) h2) (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hB) hbody

/-- `qncAmplify` is polynomial-time computable in `(C, x, k, ℓ)`. -/
theorem computableInPolyTime_qncAmplify :
    ComputableInPolyTime
      (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦ qncAmplify p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encLayeredCircuit (encPair encBits (encPair encUnary encUnary)))
      encLayeredCircuit := by
  open scoped LayeredCircuit in
  let encIn := encPair encLayeredCircuit (encPair encBits (encPair encUnary encUnary))
  have hC : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦ p.1)
      encIn encLayeredCircuit := ComputableInPolyTime.id'.fst'
  have h23 : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦ p.2)
      encIn (encPair encBits (encPair encUnary encUnary)) := ComputableInPolyTime.id'.snd'
  have hx : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦ p.2.1)
      encIn encBits := h23.fst'
  have hkℓ : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦ p.2.2)
      encIn (encPair encUnary encUnary) := h23.snd'
  have hk : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦ p.2.2.1)
      encIn encUnary := hkℓ.fst'
  have hℓ : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦ p.2.2.2)
      encIn encUnary := hkℓ.snd'
  have hw : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦ p.1.width)
      encIn encUnary := by fun_prop
  have hClayers : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦ p.1.layers)
      encIn (encList (encList encGateCode)) := by fun_prop
  have hL : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦ ampLevels p.2.2.1)
      encIn encUnary := computableInPolyTime_clog2.comp hk
  have hB : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦ ampBits p.2.2.1)
      encIn encUnary := ComputableInPolyTime.unary_add' hL (ComputableInPolyTime.const 1)
  have h2k : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦ 2 * p.2.2.1)
      encIn encUnary := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk
  have hN : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦ ampLeaves p.2.2.1)
      encIn encUnary := computableInPolyTime_cappedPow2.comp (h2k.prod hL)
  have hTB : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
      ampTreeBase p.1.width p.2.2.1) encIn encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.unary_mul' hk hw)
  have hCB : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
      ampCarryBase p.1.width p.2.2.1) encIn encUnary :=
    ComputableInPolyTime.unary_add' hTB
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul' hB hN) hB)
  have hB1 : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦ ampBits p.2.2.1 + 1)
      encIn encUnary := ComputableInPolyTime.unary_add' hB (ComputableInPolyTime.const 1)
  have hConstB : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
      ampConstBase p.1.width p.2.2.1) encIn encUnary :=
    ComputableInPolyTime.unary_add' hCB
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul' hL hN) hB1)
  have hTSB : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
      ampThreshSumBase p.1.width p.2.2.1) encIn encUnary :=
    ComputableInPolyTime.unary_add' hConstB hB
  have hTCB : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
      ampThreshCarryBase p.1.width p.2.2.1) encIn encUnary :=
    ComputableInPolyTime.unary_add' hTSB hB
  have hWidth : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
      ampWidth p.1.width p.2.2.1) encIn encUnary :=
    ComputableInPolyTime.unary_add' hTCB hB1
  -- Init layer
  have hinitL : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
      [ampInitLayer p.1.width p.2.2.1 p.2.1]) encIn (encList (encList encGateCode)) := by
    have hxList : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦ p.2.1)
        encIn (encList encBool) := (bits_encList_polyTime encBool).1.comp hx
    have hflt : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
        (List.range p.1.width).filter fun i ↦ p.2.1.getD i false) encIn (encList encUnary) :=
      ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hw)
        (ComputableInPolyTime.listGetDWithInput (hxList.comp ComputableInPolyTime.id'.fst')
          ComputableInPolyTime.id'.snd' false)
    have hinner : ComputableInPolyTime
        (fun q : (LayeredCircuit × List Bool × ℕ × ℕ) × ℕ ↦
          ((List.range q.1.1.width).filter fun i ↦ q.1.2.1.getD i false).map fun i ↦
            ((false, 1 + q.2 * q.1.1.width + i, []) : GateCode))
        (encPair encIn encUnary) (encList encGateCode) := by
      have hgate : ComputableInPolyTime
          (fun z : ((LayeredCircuit × List Bool × ℕ × ℕ) × ℕ) × ℕ ↦
            ((false, 1 + z.1.2 * z.1.1.1.width + z.2, []) : GateCode))
          (encPair (encPair encIn encUnary) encUnary) encGateCode := by
        have h1 : ComputableInPolyTime
            (fun z : ((LayeredCircuit × List Bool × ℕ × ℕ) × ℕ) × ℕ ↦ z.1)
            (encPair (encPair encIn encUnary) encUnary) (encPair encIn encUnary) :=
          ComputableInPolyTime.id'.fst'
        have hi : ComputableInPolyTime
            (fun z : ((LayeredCircuit × List Bool × ℕ × ℕ) × ℕ) × ℕ ↦ z.2)
            (encPair (encPair encIn encUnary) encUnary) encUnary :=
          ComputableInPolyTime.id'.snd'
        have h11 := h1.fst'
        have hj := h1.snd'
        have htarget := ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
            (ComputableInPolyTime.unary_mul' hj (hw.comp h11))) hi
        exact (ComputableInPolyTime.const false).prod
          (htarget.prod (ComputableInPolyTime.const []))
      have hfltQ : ComputableInPolyTime
          (fun q : (LayeredCircuit × List Bool × ℕ × ℕ) × ℕ ↦
            (List.range q.1.1.width).filter fun i ↦ q.1.2.1.getD i false)
          (encPair encIn encUnary) (encList encUnary) :=
        (ComputableInPolyTime.id' (encIn := encPair encIn encUnary)).fst'.trans hflt
      exact ComputableInPolyTime.mapWith hgate ComputableInPolyTime.id' hfltQ
    exact ComputableInPolyTime.cons'
      (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hk) hinner)
      (ComputableInPolyTime.const [])
  -- Copies layers
  have hcopiesL : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
      ampCopiesLayers p.1 p.2.2.1) encIn (encList (encList encGateCode)) := by
    have hshift : ComputableInPolyTime (fun q : ℕ × GateCode ↦ q.2.shift q.1)
        (encPair encUnary encGateCode) encGateCode := by
      have ho : ComputableInPolyTime (fun q : ℕ × GateCode ↦ q.1)
          (encPair encUnary encGateCode) encUnary := ComputableInPolyTime.id'.fst'
      have hg : ComputableInPolyTime (fun q : ℕ × GateCode ↦ q.2)
          (encPair encUnary encGateCode) encGateCode := ComputableInPolyTime.id'.snd'
      have hb : ComputableInPolyTime (fun q : ℕ × GateCode ↦ q.2.1)
          (encPair encUnary encGateCode) encBool := hg.fst'
      have htcs : ComputableInPolyTime (fun q : ℕ × GateCode ↦ q.2.2)
          (encPair encUnary encGateCode) (encPair encUnary (encList encUnary)) := hg.snd'
      have ht : ComputableInPolyTime (fun q : ℕ × GateCode ↦ q.2.2.1 + q.1)
          (encPair encUnary encGateCode) encUnary :=
        ComputableInPolyTime.unary_add' htcs.fst' ho
      have hcs : ComputableInPolyTime (fun q : ℕ × GateCode ↦ q.2.2.2.map (· + q.1))
          (encPair encUnary encGateCode) (encList encUnary) :=
        ComputableInPolyTime.mapWith
          (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'.snd'
            ComputableInPolyTime.id'.fst') ho htcs.snd'
      exact hb.prod (ht.prod hcs)
    have hlayer_step : ComputableInPolyTime
        (fun q : (LayeredCircuit × List Bool × ℕ × ℕ) × List GateCode ↦
          (List.range q.1.2.2.1).flatMap fun j ↦ q.2.map (GateCode.shift (1 + j * q.1.1.width)))
        (encPair encIn (encList encGateCode)) (encList encGateCode) := by
      have h1 : ComputableInPolyTime
          (fun q : (LayeredCircuit × List Bool × ℕ × ℕ) × List GateCode ↦ q.1)
          (encPair encIn (encList encGateCode)) encIn := ComputableInPolyTime.id'.fst'
      have hL₀ : ComputableInPolyTime
          (fun q : (LayeredCircuit × List Bool × ℕ × ℕ) × List GateCode ↦ q.2)
          (encPair encIn (encList encGateCode)) (encList encGateCode) :=
        ComputableInPolyTime.id'.snd'
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp (hk.comp h1)) ?_
      have hq : ComputableInPolyTime
          (fun z : ((LayeredCircuit × List Bool × ℕ × ℕ) × List GateCode) × ℕ ↦ z.1)
          (encPair (encPair encIn (encList encGateCode)) encUnary)
          (encPair encIn (encList encGateCode)) := ComputableInPolyTime.id'.fst'
      have hj : ComputableInPolyTime
          (fun z : ((LayeredCircuit × List Bool × ℕ × ℕ) × List GateCode) × ℕ ↦ z.2)
          (encPair (encPair encIn (encList encGateCode)) encUnary) encUnary :=
        ComputableInPolyTime.id'.snd'
      have hoff := ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.unary_mul' hj (hw.comp (h1.comp hq)))
      exact ComputableInPolyTime.mapWith hshift hoff (hL₀.comp hq)
    unfold ampCopiesLayers
    exact ComputableInPolyTime.mapWith hlayer_step ComputableInPolyTime.id' hClayers
  -- Copy-out layer
  have hcopyOutL : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
      [ampCopyOutLayer p.1.width p.2.2.1]) encIn (encList (encList encGateCode)) := by
    have hinner : ComputableInPolyTime
        (fun q : (LayeredCircuit × List Bool × ℕ × ℕ) × ℕ ↦
          ((false, ampTreeWire q.1.1.width q.1.2.2.1 0 q.2 0, [1 + q.2 * q.1.1.width]) : GateCode))
        (encPair encIn encUnary) encGateCode := by
      have h1 : ComputableInPolyTime (fun q : (LayeredCircuit × List Bool × ℕ × ℕ) × ℕ ↦ q.1)
          (encPair encIn encUnary) encIn := ComputableInPolyTime.id'.fst'
      have hj : ComputableInPolyTime (fun q : (LayeredCircuit × List Bool × ℕ × ℕ) × ℕ ↦ q.2)
          (encPair encIn encUnary) encUnary := ComputableInPolyTime.id'.snd'
      have htw : ComputableInPolyTime (fun q : (LayeredCircuit × List Bool × ℕ × ℕ) × ℕ ↦
          ampTreeWire q.1.1.width q.1.2.2.1 0 q.2 0) (encPair encIn encUnary) encUnary := by
        unfold ampTreeWire
        have hmul := ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 0) (hN.comp h1)) hj)
          (hB.comp h1)
        exact ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (hTB.comp h1) hmul) (ComputableInPolyTime.const 0)
      have hsrc := ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.unary_mul' hj (hw.comp h1))
      exact (ComputableInPolyTime.const false).prod
        (htw.prod (ComputableInPolyTime.cons' hsrc (ComputableInPolyTime.const [])))
    exact ComputableInPolyTime.cons'
      (ComputableInPolyTime.mapWith hinner ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp hk))
      (ComputableInPolyTime.const [])
  -- Adder tree layers
  have htreeL : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
      ampAdderTreeLayers p.1.width p.2.2.1) encIn (encList (encList encGateCode)) := by
    have hlevel : ComputableInPolyTime
        (fun q : (LayeredCircuit × List Bool × ℕ × ℕ) × ℕ ↦
          ampTreeLevelLayers q.1.1.width q.1.2.2.1 q.2)
        (encPair encIn encUnary) (encList (encList encGateCode)) := by
      let encQ := encPair encIn encUnary
      have hq1 : ComputableInPolyTime (fun q : (LayeredCircuit × List Bool × ℕ × ℕ) × ℕ ↦ q.1)
          encQ encIn := ComputableInPolyTime.id'.fst'
      have hr : ComputableInPolyTime (fun q : (LayeredCircuit × List Bool × ℕ × ℕ) × ℕ ↦ q.2)
          encQ encUnary := ComputableInPolyTime.id'.snd'
      have h5B : ComputableInPolyTime (fun q : (LayeredCircuit × List Bool × ℕ × ℕ) × ℕ ↦
          List.range (5 * ampBits q.1.2.2.1)) encQ (encList encUnary) :=
        ComputableInPolyTime.range.comp
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 5) (hB.comp hq1))
      have hstep_s : ComputableInPolyTime
          (fun qs : ((LayeredCircuit × List Bool × ℕ × ℕ) × ℕ) × ℕ ↦
            (List.range (cappedPow2 (2 * qs.1.1.2.2.1)
              (ampLevels qs.1.1.2.2.1 - 1 - qs.1.2))).flatMap fun idx ↦
              (rippleAdderLayers
                (ampTreeWire qs.1.1.1.width qs.1.1.2.2.1 qs.1.2 (2 * idx) 0)
                (ampTreeWire qs.1.1.1.width qs.1.1.2.2.1 qs.1.2 (2 * idx + 1) 0)
                (ampCarryWire qs.1.1.1.width qs.1.1.2.2.1 qs.1.2 idx 0)
                (ampTreeWire qs.1.1.1.width qs.1.1.2.2.1 (qs.1.2 + 1) idx 0)
                (ampBits qs.1.1.2.2.1)).getD qs.2 [])
          (encPair encQ encUnary) (encList encGateCode) := by
        let encQS := encPair encQ encUnary
        have hqs1 : ComputableInPolyTime
            (fun qs : ((LayeredCircuit × List Bool × ℕ × ℕ) × ℕ) × ℕ ↦ qs.1) encQS encQ :=
          ComputableInPolyTime.id'.fst'
        have hs : ComputableInPolyTime
            (fun qs : ((LayeredCircuit × List Bool × ℕ × ℕ) × ℕ) × ℕ ↦ qs.2) encQS encUnary :=
          ComputableInPolyTime.id'.snd'
        have hpairs : ComputableInPolyTime
            (fun qs : ((LayeredCircuit × List Bool × ℕ × ℕ) × ℕ) × ℕ ↦
              List.range (cappedPow2 (2 * qs.1.1.2.2.1) (ampLevels qs.1.1.2.2.1 - 1 - qs.1.2)))
            encQS (encList encUnary) := by
          have h1 := hq1.comp hqs1
          have hexp : ComputableInPolyTime
              (fun qs : ((LayeredCircuit × List Bool × ℕ × ℕ) × ℕ) × ℕ ↦
                ampLevels qs.1.1.2.2.1 - 1 - qs.1.2) encQS encUnary := by
            have hL1 := hL.comp h1
            have hr1 := hr.comp hqs1
            fun_prop
          have hcp := computableInPolyTime_cappedPow2.comp ((h2k.comp h1).prod hexp)
          exact ComputableInPolyTime.range.comp hcp
        refine ComputableInPolyTime.flatMapWithInput hpairs ?_
        let encQSI := encPair encQS encUnary
        have hqsi1 : ComputableInPolyTime
            (fun z : (((LayeredCircuit × List Bool × ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ z.1) encQSI encQS :=
          ComputableInPolyTime.id'.fst'
        have hidx : ComputableInPolyTime
            (fun z : (((LayeredCircuit × List Bool × ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ z.2) encQSI encUnary :=
          ComputableInPolyTime.id'.snd'
        have hbase := hq1.comp (hqs1.comp hqsi1)
        have hr' := hr.comp (hqs1.comp hqsi1)
        have hs' := hs.comp hqsi1
        have htw_fn : ∀ (rf idxF : (((LayeredCircuit × List Bool × ℕ × ℕ) × ℕ) × ℕ) × ℕ → ℕ),
            ComputableInPolyTime rf encQSI encUnary →
            ComputableInPolyTime idxF encQSI encUnary →
            ComputableInPolyTime
              (fun z ↦ ampTreeWire z.1.1.1.1.width z.1.1.1.2.2.1 (rf z) (idxF z) 0)
              encQSI encUnary := fun rf idxF hrf hidxF ↦ by
          unfold ampTreeWire
          exact ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' (hTB.comp hbase)
              (ComputableInPolyTime.unary_mul'
                (ComputableInPolyTime.unary_add'
                  (ComputableInPolyTime.unary_mul' hrf (hN.comp hbase)) hidxF)
                (hB.comp hbase)))
            (ComputableInPolyTime.const 0)
        have h2idx := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hidx
        have h2idx1 := ComputableInPolyTime.unary_add' h2idx (ComputableInPolyTime.const 1)
        have hr1 := ComputableInPolyTime.unary_add' hr' (ComputableInPolyTime.const 1)
        have hcw : ComputableInPolyTime
            (fun z : (((LayeredCircuit × List Bool × ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
              ampCarryWire z.1.1.1.1.width z.1.1.1.2.2.1 z.1.1.2 z.2 0) encQSI encUnary := by
          unfold ampCarryWire
          exact ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' (hCB.comp hbase)
              (ComputableInPolyTime.unary_mul'
                (ComputableInPolyTime.unary_add'
                  (ComputableInPolyTime.unary_mul' hr' (hN.comp hbase)) hidx)
                (hB1.comp hbase)))
            (ComputableInPolyTime.const 0)
        have hrip := computableInPolyTime_rippleAdderLayers
          (htw_fn _ _ hr' h2idx) (htw_fn _ _ hr' h2idx1) hcw (htw_fn _ _ hr1 hidx) (hB.comp hbase)
        exact ComputableInPolyTime.listGetDWithInput hrip hs' []
      unfold ampTreeLevelLayers
      dsimp only
      exact ComputableInPolyTime.mapWith hstep_s ComputableInPolyTime.id' h5B
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hL) hlevel
  -- Threshold layers
  have hthreshL : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
      ampThresholdLayers p.1.width p.2.2.1 p.2.2.2) encIn (encList (encList encGateCode)) := by
    have h4k4 : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦ 4 * p.2.2.1 + 4)
        encIn encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hk)
        (ComputableInPolyTime.const 4)
    have h2B := computableInPolyTime_cappedPow2.comp (h4k4.prod hB)
    have hc : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
        cappedPow2 (4 * p.2.2.1 + 4) (ampBits p.2.2.1) - p.2.2.2) encIn encUnary := by fun_prop
    have hinitC : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
        [((List.range (ampBits p.2.2.1)).filter fun b ↦
          decide (((cappedPow2 (4 * p.2.2.1 + 4) (ampBits p.2.2.1) - p.2.2.2) /
            cappedPow2 (4 * p.2.2.1 + 4) b) % 2 = 1)).map fun b ↦
          ((false, ampConstBase p.1.width p.2.2.1 + b, []) : GateCode)])
        encIn (encList (encList encGateCode)) := by
      have hflt : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
          (List.range (ampBits p.2.2.1)).filter fun b ↦
            decide (((cappedPow2 (4 * p.2.2.1 + 4) (ampBits p.2.2.1) - p.2.2.2) /
              cappedPow2 (4 * p.2.2.1 + 4) b) % 2 = 1)) encIn (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hB) ?_
        have h1 : ComputableInPolyTime (fun q : (LayeredCircuit × List Bool × ℕ × ℕ) × ℕ ↦ q.1)
            (encPair encIn encUnary) encIn := ComputableInPolyTime.id'.fst'
        have hb : ComputableInPolyTime (fun q : (LayeredCircuit × List Bool × ℕ × ℕ) × ℕ ↦ q.2)
            (encPair encIn encUnary) encUnary := ComputableInPolyTime.id'.snd'
        have hpowb := computableInPolyTime_cappedPow2.comp ((h4k4.comp h1).prod hb)
        have hc1 := hc.comp h1
        fun_prop
      have hgate : ComputableInPolyTime
          (fun q : (LayeredCircuit × List Bool × ℕ × ℕ) × ℕ ↦
            ((false, ampConstBase q.1.1.width q.1.2.2.1 + q.2, []) : GateCode))
          (encPair encIn encUnary) encGateCode := by
        have h1 : ComputableInPolyTime (fun q : (LayeredCircuit × List Bool × ℕ × ℕ) × ℕ ↦ q.1)
            (encPair encIn encUnary) encIn := ComputableInPolyTime.id'.fst'
        have hb : ComputableInPolyTime (fun q : (LayeredCircuit × List Bool × ℕ × ℕ) × ℕ ↦ q.2)
            (encPair encIn encUnary) encUnary := ComputableInPolyTime.id'.snd'
        exact (ComputableInPolyTime.const false).prod
          ((ComputableInPolyTime.unary_add' (h1.trans hConstB) hb).prod
            (ComputableInPolyTime.const []))
      have hmap := ComputableInPolyTime.mapWith hgate ComputableInPolyTime.id' hflt
      exact ComputableInPolyTime.cons' hmap (ComputableInPolyTime.const [])
    have hrootW : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
        ampTreeWire p.1.width p.2.2.1 (ampLevels p.2.2.1) 0 0) encIn encUnary := by
      unfold ampTreeWire
      exact ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hTB
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul' hL hN) (ComputableInPolyTime.const 0)) hB))
        (ComputableInPolyTime.const 0)
    have haddC := computableInPolyTime_rippleAdderLayers hrootW hConstB hTCB hTSB hB
    have hcopyAns : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
        [[((false, 0, [ampThreshCarryBase p.1.width p.2.2.1 + ampBits p.2.2.1]) : GateCode)]])
        encIn (encList (encList encGateCode)) := by
      have hsrc := ComputableInPolyTime.unary_add' hTCB hB
      have hg : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
          ((false, 0, [ampThreshCarryBase p.1.width p.2.2.1 + ampBits p.2.2.1]) : GateCode))
          encIn encGateCode :=
        (ComputableInPolyTime.const false).prod
          ((ComputableInPolyTime.const 0).prod
            (ComputableInPolyTime.cons' hsrc (ComputableInPolyTime.const [])))
      exact ComputableInPolyTime.cons'
        (ComputableInPolyTime.cons' hg (ComputableInPolyTime.const []))
        (ComputableInPolyTime.const [])
    unfold ampThresholdLayers
    dsimp only
    exact ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hinitC haddC) hcopyAns
  -- Assemble all branches of `qncAmplify`
  have hmainLayers := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' hinitL hcopiesL) hcopyOutL) htreeL) hthreshL
  have hmain : ComputableInPolyTime
      (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
        ({ width := ampWidth p.1.width p.2.2.1
           layers := [ampInitLayer p.1.width p.2.2.1 p.2.1] ++ ampCopiesLayers p.1 p.2.2.1 ++
             [ampCopyOutLayer p.1.width p.2.2.1] ++ ampAdderTreeLayers p.1.width p.2.2.1 ++
             ampThresholdLayers p.1.width p.2.2.1 p.2.2.2 } : LayeredCircuit))
      encIn encLayeredCircuit :=
    encLayeredCircuit_mk_polyTime hWidth hmainLayers
  have hgt : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
      decide (p.2.2.1 < p.2.2.2)) encIn encBool := by fun_prop
  have hinner := ComputableInPolyTime.ite' hgt
    (ComputableInPolyTime.const ({ width := 1, layers := [] } : LayeredCircuit)) hmain
  have heq0 : ComputableInPolyTime (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦
      decide (p.2.2.2 = 0)) encIn encBool := by fun_prop
  have hfun : (fun p : LayeredCircuit × List Bool × ℕ × ℕ ↦ qncAmplify p.1 p.2.1 p.2.2.1 p.2.2.2) =
      fun p ↦
        if decide (p.2.2.2 = 0) then ({ width := 1, layers := [[(false, 0, [])]] } : LayeredCircuit)
        else if decide (p.2.2.1 < p.2.2.2) then ({ width := 1, layers := [] } : LayeredCircuit)
        else
          { width := ampWidth p.1.width p.2.2.1
            layers := [ampInitLayer p.1.width p.2.2.1 p.2.1] ++ ampCopiesLayers p.1 p.2.2.1 ++
              [ampCopyOutLayer p.1.width p.2.2.1] ++ ampAdderTreeLayers p.1.width p.2.2.1 ++
              ampThresholdLayers p.1.width p.2.2.1 p.2.2.2 } := by
    funext p
    unfold qncAmplify
    simp only [decide_eq_true_eq]
  rw [hfun]
  exact ComputableInPolyTime.ite' heq0
    (ComputableInPolyTime.const ({ width := 1, layers := [[(false, 0, [])]] } : LayeredCircuit))
    hinner

end Papers.arxiv_2608_19158
