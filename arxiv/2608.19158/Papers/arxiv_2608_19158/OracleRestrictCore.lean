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

public import Papers.arxiv_2608_19158.OraclePrefix

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Polylogarithmic-Depth Oracle-Restriction Circuit Construction (`restrictCircuit`)

This module defines the list-based oracle restriction bridge (`queryBitsOfWord`,
`restrictOracleList`, `restrictionOfList`), the general parallel layer-block transposer
(`transposeBlocks`), and the polylogarithmic-depth oracle-restriction circuit compiler
`restrictCircuit C π` that answers queries in `π` locally via parallel reversible lookup and
phase kickback while masking restricted queries before invoking the underlying oracle `O`.

We establish well-formedness (`wellFormed_restrictCircuit`), query-round and parallel-slot
invariance, and polylogarithmic depth overhead (`depth_restrictCircuit_le`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Polynomial-time uniform computability and
exact acceptance-probability / query-weight soundness are proved in `OracleRestrictPoly.lean` and
`OracleRestrict.lean`.

## Main definitions

* `Papers.arxiv_2608_19158.queryBitsOfWord`, `restrictOracleList`, `restrictionOfList`.
* `Papers.arxiv_2608_19158.transposeBlocks`, `parallelZLayers`.
* `Papers.arxiv_2608_19158.restrictCircuit`.

## Main results

* `Papers.arxiv_2608_19158.oracleFinVec_restrictOracleList`.
* `Papers.arxiv_2608_19158.wellFormed_restrictCircuit`, `depth_restrictCircuit_le`,
  `queryRounds_restrictCircuit`, `maxParallelSlots_restrictCircuit`, `queryWidth_restrictCircuit`.
* `Papers.arxiv_2608_19158.computableInPolyTime_transposeBlocks`.
-/

public section

open Cslib Cslib.Quantum Cslib.BitString Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Bit Representation of Query Words and List-Represented Restrictions -/

private lemma lsbValue_append_local (a b : List Bool) :
    lsbValue (a ++ b) = lsbValue a + 2 ^ a.length * lsbValue b := by
  induction a with
  | nil => simp [lsbValue]
  | cons x xs ih =>
    simp only [List.cons_append, lsbValue, List.length_cons, ih]
    cases x <;> simp [Bool.toNat] <;> ring

private lemma lsbValue_replicate_false_local (k : ℕ) :
    lsbValue (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, lsbValue, ih]

/-- `(m + 1)`-bit LSB-first encoding of a query word `w` (`w.length ≤ m`) matching
`encodeQueryNat w`. -/
@[expose] def queryBitsOfWord (m : ℕ) (w : List Bool) : List Bool :=
  w ++ [true] ++ List.replicate (m - w.length) false

lemma length_queryBitsOfWord {m : ℕ} {w : List Bool} (hw : w.length ≤ m) :
    (queryBitsOfWord m w).length = m + 1 := by
  simp [queryBitsOfWord]; omega

lemma lsbValue_queryBitsOfWord (m : ℕ) (w : List Bool) :
    lsbValue (queryBitsOfWord m w) = encodeQueryNat w := by
  unfold queryBitsOfWord
  rw [lsbValue_append_local, lsbValue_replicate_false_local, mul_zero, add_zero,
    lsbValue_append_local, encodeQueryNat_eq_add_pow]
  simp [lsbValue]

lemma lsbValue_inj : ∀ {l₁ l₂ : List Bool},
    l₁.length = l₂.length → lsbValue l₁ = lsbValue l₂ → l₁ = l₂
  | [], [], _, _ => rfl
  | b₁ :: t₁, b₂ :: t₂, hlen, hval => by
      simp only [lsbValue] at hval
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> simp [Bool.toNat] at hval ⊢ <;> omega
      subst hb
      have ht : lsbValue t₁ = lsbValue t₂ := by omega
      exact congrArg (b₁ :: ·) (lsbValue_inj (by simpa using hlen) ht)

lemma queryBitsOfWord_eq_iff_encode {m : ℕ} {bs w : List Bool}
    (hbs : bs.length = m + 1) (hw : w.length ≤ m) :
    (∀ b < m + 1, bs.getD b false = (queryBitsOfWord m w).getD b false) ↔
      lsbValue bs = encodeQueryNat w := by
  constructor
  · intro hall
    have heq : bs = queryBitsOfWord m w := by
      refine List.ext_getElem (by rw [hbs, length_queryBitsOfWord hw]) fun i hi _ ↦ ?_
      have hi' : i < m + 1 := by omega
      have h1 := hall i hi'
      rwa [List.getD_eq_getElem _ _ (by omega),
        List.getD_eq_getElem _ _ (by rw [length_queryBitsOfWord hw]; exact hi')] at h1
    rw [heq, lsbValue_queryBitsOfWord]
  · intro hval b hb
    have heq : bs = queryBitsOfWord m w :=
      lsbValue_inj (by rw [hbs, length_queryBitsOfWord hw])
        (hval.trans (lsbValue_queryBitsOfWord m w).symm)
    rw [heq]

/-- Override an oracle `O` on all `(w, v)` entries in an association list `π`. -/
@[expose] def restrictOracleList (π : List (List Bool × Bool)) (O : Oracle) : Oracle :=
  fun w ↦ match π.find? fun p ↦ p.1 == w with
    | some p => p.2
    | none => O w

lemma restrictOracleList_apply (π : List (List Bool × Bool)) (O : Oracle) (w : List Bool) :
    restrictOracleList π O w =
      match π.find? fun p ↦ p.1 == w with | some p => p.2 | none => O w := rfl

/-- Finite `Restriction (2 ^ (m + 1) - 1)` induced by an association list `π`. -/
@[expose] def restrictionOfList (m : ℕ) (π : List (List Bool × Bool)) :
    Restriction (2 ^ (m + 1) - 1) :=
  fun i ↦ (π.find? fun p ↦ p.1 == queryWordOfFin m i).map Prod.snd

lemma restrictionOfList_apply (m : ℕ) (π : List (List Bool × Bool))
    (i : Fin (2 ^ (m + 1) - 1)) :
    restrictionOfList m π i = (π.find? fun p ↦ p.1 == queryWordOfFin m i).map Prod.snd := rfl

lemma oracleFinVec_restrictOracleList (m : ℕ) (π : List (List Bool × Bool)) (O : Oracle) :
    oracleFinVec m (restrictOracleList π O) =
      restrictInput (restrictionOfList m π) (oracleFinVec m O) := by
  funext i
  rw [oracleFinVec_apply]
  unfold restrictOracleList
  cases h : π.find? (fun p ↦ p.1 == queryWordOfFin m i) with
  | none =>
    have hnone : restrictionOfList m π i = none := by simp [restrictionOfList, h]
    rw [restrictInput_eq_of_none hnone, oracleFinVec_apply]
  | some p =>
    have hsome : restrictionOfList m π i = some p.2 := by simp [restrictionOfList, h]
    rw [restrictInput_eq_of_some hsome]

lemma find?_filter_length_le {m : ℕ} (π : List (List Bool × Bool)) {w : List Bool}
    (hw : w.length ≤ m) :
    (π.filter fun p ↦ decide (p.1.length ≤ m)).find? (fun p ↦ p.1 == w) =
      π.find? (fun p ↦ p.1 == w) := by
  induction π with
  | nil => rfl
  | cons p rest ih =>
    rw [List.filter_cons]
    by_cases hpw : p.1 = w
    · simp [hpw, hw]
    · have hbeq : (p.1 == w) = false := beq_eq_false_iff_ne.mpr hpw
      by_cases hlen : p.1.length ≤ m
      · simp [hlen, hbeq, ih]
      · simp [hlen, hbeq, ih]

lemma restrictOracleList_filter_eq {m : ℕ} (π : List (List Bool × Bool)) (O : Oracle)
    {w : List Bool} (hw : w.length ≤ m) :
    restrictOracleList (π.filter fun p ↦ decide (p.1.length ≤ m)) O w =
      restrictOracleList π O w := by
  unfold restrictOracleList
  rw [find?_filter_length_le π hw]

lemma restrictionOfList_filter_eq (m : ℕ) (π : List (List Bool × Bool)) :
    restrictionOfList m (π.filter fun p ↦ decide (p.1.length ≤ m)) =
      restrictionOfList m π := by
  funext i
  unfold restrictionOfList
  rw [find?_filter_length_le π (length_queryWordOfFin_le m i)]

/-! ### Part 2: General Parallel Layer-Block Transposition and Parallel-`Z` Layers -/

/-- Execute a list of layered gate-blocks in parallel, layer by layer, for `D` layers. -/
@[expose] def transposeBlocks (D : ℕ) (blocks : List (List (List GateCode))) :
    List (List GateCode) :=
  (List.range D).map fun r ↦ blocks.flatMap fun B ↦ B.getD r []

lemma transposeBlocks_eq (D : ℕ) (blocks : List (List (List GateCode))) :
    transposeBlocks D blocks =
      (List.range D).map fun r ↦ blocks.flatMap fun B ↦ B.getD r [] := rfl

lemma length_transposeBlocks (D : ℕ) (blocks : List (List (List GateCode))) :
    (transposeBlocks D blocks).length = D := by
  simp [transposeBlocks]

lemma mem_gateCodeWires_of_mem_transposeBlocks {D : ℕ} {blocks : List (List (List GateCode))}
    {layer : List GateCode} (hl : layer ∈ transposeBlocks D blocks) {g : GateCode}
    (hg : g ∈ layer) :
    ∃ B ∈ blocks, ∃ l ∈ B, g ∈ l := by
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hl
  obtain ⟨B, hB, hgB⟩ := List.mem_flatMap.mp hg
  by_cases hr : r < B.length
  · rw [List.getD_eq_getElem _ _ hr] at hgB
    exact ⟨B, hB, B[r], List.getElem_mem hr, hgB⟩
  · rw [List.getD_eq_default _ _ (not_lt.mp hr)] at hgB; simp at hgB

lemma wellFormed_transposeBlocks {m D : ℕ} {blocks : List (List (List GateCode))}
    (hwf : ∀ B ∈ blocks, ∀ l ∈ B, WellFormedGateLayer m l)
    (hdisj : blocks.Pairwise fun B₁ B₂ ↦
      ∀ l₁ ∈ B₁, ∀ g₁ ∈ l₁, ∀ l₂ ∈ B₂, ∀ g₂ ∈ l₂,
        ∀ w ∈ gateCodeWires g₁, w ∉ gateCodeWires g₂) :
    ∀ layer ∈ transposeBlocks D blocks, WellFormedGateLayer m layer := by
  intro layer hl
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hl
  rw [wellFormedGateLayer_iff]
  refine ⟨fun g hg ↦ ?_, ?_⟩
  · obtain ⟨B, hB, hgB⟩ := List.mem_flatMap.mp hg
    by_cases hr : r < B.length
    · rw [List.getD_eq_getElem _ _ hr] at hgB
      exact ((wellFormedGateLayer_iff m _).mp (hwf B hB B[r] (List.getElem_mem hr))).1 g hgB
    · rw [List.getD_eq_default _ _ (not_lt.mp hr)] at hgB; simp at hgB
  · rw [List.flatMap_assoc, List.nodup_flatMap]
    refine ⟨fun B hB ↦ ?_, ?_⟩
    · by_cases hr : r < B.length
      · rw [List.getD_eq_getElem _ _ hr]
        exact ((wellFormedGateLayer_iff m _).mp (hwf B hB B[r] (List.getElem_mem hr))).2
      · rw [List.getD_eq_default _ _ (not_lt.mp hr)]; simp
    · refine hdisj.imp fun {B₁ B₂} hpw w hw₁ hw₂ ↦ ?_
      obtain ⟨g₁, hg₁, hw₁'⟩ := List.mem_flatMap.mp hw₁
      obtain ⟨g₂, hg₂, hw₂'⟩ := List.mem_flatMap.mp hw₂
      by_cases hr₁ : r < B₁.length
      · rw [List.getD_eq_getElem _ _ hr₁] at hg₁
        by_cases hr₂ : r < B₂.length
        · rw [List.getD_eq_getElem _ _ hr₂] at hg₂
          exact hpw B₁[r] (List.getElem_mem hr₁) g₁ hg₁ B₂[r] (List.getElem_mem hr₂) g₂ hg₂ w
            hw₁' hw₂'
        · rw [List.getD_eq_default _ _ (not_lt.mp hr₂)] at hg₂; simp at hg₂
      · rw [List.getD_eq_default _ _ (not_lt.mp hr₁)] at hg₁; simp at hg₁

lemma classical_transposeBlocks {D : ℕ} {blocks : List (List (List GateCode))}
    (hcl : ∀ B ∈ blocks, ∀ l ∈ B, ∀ g ∈ l, g.1 = false) :
    ∀ layer ∈ transposeBlocks D blocks, ∀ g ∈ layer, g.1 = false := by
  intro layer hl g hg
  obtain ⟨B, hB, l, hlB, hgl⟩ := mem_gateCodeWires_of_mem_transposeBlocks hl hg
  exact hcl B hB l hlB g hgl

lemma classicalRun_transposeBlocks {m D : ℕ} {blocks : List (List (List GateCode))}
    (hlen : ∀ B ∈ blocks, B.length = D)
    (hwf : ∀ B ∈ blocks, ∀ l ∈ B, WellFormedGateLayer m l)
    (hcl : ∀ B ∈ blocks, ∀ l ∈ B, ∀ g ∈ l, g.1 = false)
    (hdisj : blocks.Pairwise fun B₁ B₂ ↦
      ∀ l₁ ∈ B₁, ∀ g₁ ∈ l₁, ∀ l₂ ∈ B₂, ∀ g₂ ∈ l₂,
        ∀ w ∈ gateCodeWires g₁, w ∉ gateCodeWires g₂)
    (x : Fin m → Bool) :
    GateCode.classicalRun (transposeBlocks D blocks).flatten x =
      GateCode.classicalRun (blocks.flatMap List.flatten) x := by
  have hcl₁ : GateCode.IsClassical m (transposeBlocks D blocks).flatten :=
    isClassical_flatten_of_layers (wellFormed_transposeBlocks hwf hdisj)
      (classical_transposeBlocks hcl)
  have hcl₂ : GateCode.IsClassical m (blocks.flatMap List.flatten) := fun g hg ↦ by
    obtain ⟨B, hB, hgB⟩ := List.mem_flatMap.mp hg
    obtain ⟨l, hlB, hgl⟩ := List.mem_flatten.mp hgB
    exact ⟨hcl B hB l hlB g hgl, ((wellFormedGateLayer_iff m l).mp (hwf B hB l hlB)).1 g hgl⟩
  exact classicalRun_eq_of_matrix_eq hcl₁ hcl₂
    (ofCodes_transpose_eq_flatMap D blocks hlen hdisj) x

/-- Three parallel layers `[H on kicks, X on kicks, H on kicks]` applying `Z` simultaneously to
every wire in `kicks`. -/
@[expose] def parallelZLayers (kicks : List ℕ) : List (List GateCode) :=
  [ kicks.map fun k ↦ (true, k, []),
    kicks.map fun k ↦ (false, k, []),
    kicks.map fun k ↦ (true, k, []) ]

lemma parallelZLayers_eq (kicks : List ℕ) :
    parallelZLayers kicks =
      [ kicks.map fun k ↦ (true, k, []), kicks.map fun k ↦ (false, k, []),
        kicks.map fun k ↦ (true, k, []) ] := rfl

lemma length_parallelZLayers (kicks : List ℕ) : (parallelZLayers kicks).length = 3 := rfl

lemma wellFormed_parallelZLayers {m : ℕ} {kicks : List ℕ}
    (hnd : kicks.Nodup) (hlt : ∀ k ∈ kicks, k < m) :
    ∀ layer ∈ parallelZLayers kicks, WellFormedGateLayer m layer := by
  have hflat : (kicks.flatMap fun k ↦ [k]) = kicks := by simp
  intro layer hl
  simp only [parallelZLayers, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · rw [wellFormedGateLayer_iff]
    refine ⟨fun g hg ↦ ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg; exact ⟨hlt k hk, rfl⟩
    · rw [List.flatMap_map]
      simpa only [gateCodeWires_eq, hflat] using hnd
  · exact wellFormedGateLayer_not_list hnd hlt (fun _ _ _ _ h ↦ h)
  · rw [wellFormedGateLayer_iff]
    refine ⟨fun g hg ↦ ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg; exact ⟨hlt k hk, rfl⟩
    · rw [List.flatMap_map]
      simpa only [gateCodeWires_eq, hflat] using hnd

/-- Well-formedness of a filtered list of parallel CNOTs `(false, dst j, [src j])`. -/
lemma wellFormedGateLayer_cnot_list {m : ℕ} {js : List ℕ} {dst src : ℕ → ℕ}
    (hnd : js.Nodup)
    (hdst_lt : ∀ j ∈ js, dst j < m) (hsrc_lt : ∀ j ∈ js, src j < m)
    (hdst_inj : ∀ i ∈ js, ∀ j ∈ js, dst i = dst j → i = j)
    (hsrc_inj : ∀ i ∈ js, ∀ j ∈ js, src i = src j → i = j)
    (hdisj : ∀ i ∈ js, ∀ j ∈ js, dst i ≠ src j) :
    WellFormedGateLayer m (js.map fun j ↦ ((false, dst j, [src j]) : GateCode)) := by
  rw [wellFormedGateLayer_iff]
  refine ⟨fun g hg ↦ ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    refine ⟨by simp, by simp [hdisj j hj j hj], fun w hw ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hdst_lt j hj
    · exact hsrc_lt j hj
  · rw [List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun j hj ↦ by simp [gateCodeWires_eq, hdisj j hj j hj], ?_⟩
    refine List.Pairwise.imp_of_mem (fun {i j} hi hj hij ↦ ?_) hnd
    intro w hw1 hw2
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
    · exact hij (hdst_inj i hi j hj h)
    · exact hdisj i hi j hj h
    · exact hdisj j hj i hi h.symm
    · exact hij (hsrc_inj i hi j hj h)

/-- Classical action of a filtered list of parallel CNOTs `(false, dst j, [src j])`. -/
lemma readBit_classicalRun_cnot_list {m : ℕ} {js : List ℕ} {dst src : ℕ → ℕ}
    (hnd : js.Nodup)
    (hdst_lt : ∀ j ∈ js, dst j < m)
    (hdst_inj : ∀ i ∈ js, ∀ j ∈ js, dst i = dst j → i = j)
    (hdisj : ∀ i ∈ js, ∀ j ∈ js, dst i ≠ src j)
    (x : Fin m → Bool) (q : ℕ) :
    readBit (GateCode.classicalRun
      (js.map fun j ↦ ((false, dst j, [src j]) : GateCode)) x) q =
      match js.find? fun j ↦ dst j == q with
      | some j => readBit x q ^^ readBit x (src j)
      | none => readBit x q := by
  induction js generalizing x with
  | nil => simp
  | cons a rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hrest_nd⟩
    rw [List.map_cons, GateCode.classicalRun_cons]
    have hrec := ih hrest_nd
      (fun j hj ↦ hdst_lt j (List.mem_cons_of_mem _ hj))
      (fun i hi j hj ↦ hdst_inj i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))
      (fun i hi j hj ↦ hdisj i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))
      (GateCode.classicalStep (false, dst a, [src a]) x)
    rw [hrec, List.find?_cons]
    by_cases hqa : dst a = q
    · have hnone : (rest.find? fun j ↦ dst j == q) = none := by
        rw [List.find?_eq_none]
        intro j hj hbeq
        have hjq : dst j = q := beq_iff_eq.mp hbeq
        have hja : j = a := hdst_inj j (List.mem_cons_of_mem _ hj) a (List.mem_cons_self ..)
          (hjq.trans hqa.symm)
        subst hja; exact ha_not hj
      rw [beq_iff_eq.mpr hqa, hnone]
      have hq_lt : q < m := hqa ▸ hdst_lt a (List.mem_cons_self ..)
      simp [GateCode.readBit_classicalStep, hqa, hq_lt]
    · rw [beq_eq_false_iff_ne.mpr hqa]
      have hstep_q : readBit (GateCode.classicalStep (false, dst a, [src a]) x) q =
          readBit x q := by
        simp [GateCode.readBit_classicalStep, Ne.symm hqa]
      cases hfind : rest.find? (fun j ↦ dst j == q) with
      | none => exact hstep_q
      | some j =>
        have hj_mem : j ∈ rest := List.mem_of_find?_eq_some hfind
        have hne_src : src j ≠ dst a :=
          (hdisj a (List.mem_cons_self ..) j (List.mem_cons_of_mem _ hj_mem)).symm
        have hstep_s : readBit (GateCode.classicalStep (false, dst a, [src a]) x) (src j) =
            readBit x (src j) := by
          simp [GateCode.readBit_classicalStep, hne_src]
        dsimp only
        rw [hstep_q, hstep_s]

/-! ### Part 3: Wire Layout and Definition of `restrictCircuit` -/

/-- Exact ancilla-bank stride per parallel oracle slot for query width `m` and `K` entries. -/
@[expose] def restrictSlotStride (m K : ℕ) : ℕ :=
  let Lk := Nat.clog 2 K; let Pk := cappedPow2 (2 * K + 2) Lk
  let Lm := Nat.clog 2 (m + 1); let Pm := cappedPow2 (2 * (m + 1) + 2) Lm
  let Lm2 := Nat.clog 2 (m + 2); let Pm2 := cappedPow2 (2 * (m + 2) + 2) Lm2
  (m + 1) * Pk + K * Pm + K * (max Lm 1 * Pm) + Pk + Pk +
    max Lk 1 * Pk + max Lk 1 * Pk + 1 + Pm2 + (m + 2) + 1

/-- Exact number of classical pre-query layers per parallel oracle slot. -/
@[expose] def restrictSlotPreDepth (m K : ℕ) : ℕ :=
  let Lk := Nat.clog 2 K; let Lm := Nat.clog 2 (m + 1); let Lm2 := Nat.clog 2 (m + 2)
  (Lk + 1) + 2 + max Lm 1 + 2 + (if Lk = 0 then 1 else 2 * Lk) + 2 + (Lm2 + 1) + 2

/-- Offset of the masked query wires (`m + 1` wires) inside a slot's ancilla bank. -/
@[expose] def restrictOffQsMask (m K : ℕ) : ℕ :=
  let Lk := Nat.clog 2 K; let Pk := cappedPow2 (2 * K + 2) Lk
  let Lm := Nat.clog 2 (m + 1); let Pm := cappedPow2 (2 * (m + 1) + 2) Lm
  let Lm2 := Nat.clog 2 (m + 2); let Pm2 := cappedPow2 (2 * (m + 2) + 2) Lm2
  (m + 1) * Pk + K * Pm + K * (max Lm 1 * Pm) + Pk + Pk +
    max Lk 1 * Pk + max Lk 1 * Pk + 1 + Pm2

/-- Offset of the kickback wire inside a slot's ancilla bank. -/
@[expose] def restrictOffKick (m K : ℕ) : ℕ :=
  restrictOffQsMask m K + (m + 2)

/-- Classical pre-query layers for one parallel oracle slot `s = (qs, ph)` using clean ancilla
bank `[base, base + restrictSlotStride m πm.length)`. -/
@[expose] def slotRestrictPreLayers (m : ℕ) (πm : List (List Bool × Bool))
    (s : OracleSlot) (base : ℕ) : List (List GateCode) :=
  let K := πm.length; let Lk := Nat.clog 2 K; let capK := 2 * K + 2; let Pk := cappedPow2 capK Lk
  let Lm := Nat.clog 2 (m + 1); let capM := 2 * (m + 1) + 2; let Pm := cappedPow2 capM Lm
  let Lm2 := Nat.clog 2 (m + 2); let capM2 := 2 * (m + 2) + 2; let Pm2 := cappedPow2 capM2 Lm2
  let offEq := (m + 1) * Pk; let offAnd := offEq + K * Pm; let andSz := max Lm 1 * Pm
  let offHitIn := offAnd + K * andSz; let offValIn := offHitIn + Pk; let offXorHit := offValIn + Pk
  let xorSz := max Lk 1 * Pk; let offXorVal := offXorHit + xorSz
  let notHitW := base + offXorVal + xorSz; let maskFanBase := notHitW + 1
  let qsMaskBase := maskFanBase + Pm2; let kickW := qsMaskBase + (m + 2)
  let fanQs := transposeBlocks (Lk + 1)
    ((List.range (m + 1)).map fun b ↦ fanOutTreeLayers capK (s.1.getD b 0) (base + b * Pk) Lk)
  let eqCopy : List GateCode :=
    (List.range (K * (m + 1))).map fun idx ↦
      (false, base + offEq + (idx / (m + 1)) * Pm + (idx % (m + 1)),
        [base + (idx % (m + 1)) * Pk + (idx / (m + 1))])
  let eqFlip : List GateCode :=
    ((List.range (K * Pm)).filter fun idx ↦
      let k := idx / Pm; let b := idx % Pm
      if b < m + 1 then !(queryBitsOfWord m (πm.getD k ([], false)).1).getD b false else true).map
        fun idx ↦ (false, base + offEq + idx, [])
  let andStage := transposeBlocks (max Lm 1)
    ((List.range K).map fun k ↦
      andTreeLayers capM (base + offEq + k * Pm) (base + offAnd + k * andSz) Lm)
  let hitCopy : List GateCode :=
    (List.range K).map fun k ↦
      (false, base + offHitIn + k, [binTreeOutWire (base + offAnd + k * andSz) Pm Lm])
  let valCopy : List GateCode :=
    ((List.range K).filter fun k ↦ (πm.getD k ([], false)).2).map fun k ↦
      (false, base + offValIn + k, [binTreeOutWire (base + offAnd + k * andSz) Pm Lm])
  let xorD := if Lk = 0 then 1 else 2 * Lk
  let xorStage := transposeBlocks xorD
    [ xorTreeLayers capK (base + offHitIn) (base + offXorHit) Lk,
      xorTreeLayers capK (base + offValIn) (base + offXorVal) Lk ]
  let anyHitW := binTreeOutWire (base + offXorHit) Pk Lk
  let valOutW := binTreeOutWire (base + offXorVal) Pk Lk
  let notHitLs : List (List GateCode) :=
    [[(false, notHitW, [anyHitW])], [(false, notHitW, [])]]
  let maskFan := fanOutTreeLayers capM2 notHitW maskFanBase Lm2
  let maskSlot : List GateCode :=
    (List.range (m + 2)).map fun b ↦
      (false, qsMaskBase + b, [if b < m + 1 then s.1.getD b 0 else s.2, maskFanBase + b])
  let kickL : List GateCode := [(false, kickW, [s.2, valOutW])]
  fanQs ++ [eqCopy, eqFlip] ++ andStage ++ [hitCopy, valCopy] ++ xorStage ++
    notHitLs ++ maskFan ++ [maskSlot, kickL]

lemma slotRestrictPreLayers_eq (m : ℕ) (πm : List (List Bool × Bool))
    (s : OracleSlot) (base : ℕ) :
    slotRestrictPreLayers m πm s base =
      let K := πm.length; let Lk := Nat.clog 2 K; let capK := 2 * K + 2
      let Pk := cappedPow2 capK Lk; let Lm := Nat.clog 2 (m + 1); let capM := 2 * (m + 1) + 2
      let Pm := cappedPow2 capM Lm; let Lm2 := Nat.clog 2 (m + 2); let capM2 := 2 * (m + 2) + 2
      let Pm2 := cappedPow2 capM2 Lm2; let offEq := (m + 1) * Pk; let offAnd := offEq + K * Pm
      let andSz := max Lm 1 * Pm; let offHitIn := offAnd + K * andSz; let offValIn := offHitIn + Pk
      let offXorHit := offValIn + Pk; let xorSz := max Lk 1 * Pk; let offXorVal := offXorHit + xorSz
      let notHitW := base + offXorVal + xorSz; let maskFanBase := notHitW + 1
      let qsMaskBase := maskFanBase + Pm2; let kickW := qsMaskBase + (m + 2)
      let fanQs := transposeBlocks (Lk + 1)
        ((List.range (m + 1)).map fun b ↦ fanOutTreeLayers capK (s.1.getD b 0) (base + b * Pk) Lk)
      let eqCopy : List GateCode :=
        (List.range (K * (m + 1))).map fun idx ↦
          (false, base + offEq + (idx / (m + 1)) * Pm + (idx % (m + 1)),
            [base + (idx % (m + 1)) * Pk + (idx / (m + 1))])
      let eqFlip : List GateCode :=
        ((List.range (K * Pm)).filter fun idx ↦
          let k := idx / Pm; let b := idx % Pm
          if b < m + 1 then !(queryBitsOfWord m (πm.getD k ([], false)).1).getD b false
          else true).map fun idx ↦ (false, base + offEq + idx, [])
      let andStage := transposeBlocks (max Lm 1)
        ((List.range K).map fun k ↦
          andTreeLayers capM (base + offEq + k * Pm) (base + offAnd + k * andSz) Lm)
      let hitCopy : List GateCode :=
        (List.range K).map fun k ↦
          (false, base + offHitIn + k, [binTreeOutWire (base + offAnd + k * andSz) Pm Lm])
      let valCopy : List GateCode :=
        ((List.range K).filter fun k ↦ (πm.getD k ([], false)).2).map fun k ↦
          (false, base + offValIn + k, [binTreeOutWire (base + offAnd + k * andSz) Pm Lm])
      let xorD := if Lk = 0 then 1 else 2 * Lk
      let xorStage := transposeBlocks xorD
        [ xorTreeLayers capK (base + offHitIn) (base + offXorHit) Lk,
          xorTreeLayers capK (base + offValIn) (base + offXorVal) Lk ]
      let anyHitW := binTreeOutWire (base + offXorHit) Pk Lk
      let valOutW := binTreeOutWire (base + offXorVal) Pk Lk
      let notHitLs : List (List GateCode) :=
        [[(false, notHitW, [anyHitW])], [(false, notHitW, [])]]
      let maskFan := fanOutTreeLayers capM2 notHitW maskFanBase Lm2
      let maskSlot : List GateCode :=
        (List.range (m + 2)).map fun b ↦
          (false, qsMaskBase + b, [if b < m + 1 then s.1.getD b 0 else s.2, maskFanBase + b])
      let kickL : List GateCode := [(false, kickW, [s.2, valOutW])]
      fanQs ++ [eqCopy, eqFlip] ++ andStage ++ [hitCopy, valCopy] ++ xorStage ++
        notHitLs ++ maskFan ++ [maskSlot, kickL] := rfl

/-- Masked oracle slot produced for parallel slot `j` of a query layer. -/
@[expose] def restrictMaskedSlot (W m K j : ℕ) : OracleSlot :=
  let qsBase := W + j * restrictSlotStride m K + restrictOffQsMask m K
  ((List.range (m + 1)).map (qsBase + ·), qsBase + (m + 1))

/-- Kickback wire produced for parallel slot `j` of a query layer. -/
@[expose] def restrictKickWire (W m K j : ℕ) : ℕ :=
  W + j * restrictSlotStride m K + restrictOffKick m K

/-- Replace one `OracleLayer` of `C` with its restricted sandwich (`gates` pass through unchanged;
`query slots` becomes `preGs ++ [.query slots'] ++ parallelZ ++ preGs.rev`). -/
@[expose] def restrictOracleLayer (W m : ℕ) (πm : List (List Bool × Bool)) :
    OracleLayer → List OracleLayer
  | .gates gs => [.gates gs]
  | .query slots =>
      let K := πm.length; let stride := restrictSlotStride m K; let D := restrictSlotPreDepth m K
      let preGs := transposeBlocks D
        ((List.range slots.length).map fun j ↦
          slotRestrictPreLayers m πm (slots.getD j ([], 0)) (W + j * stride))
      let slots' := (List.range slots.length).map (restrictMaskedSlot W m K)
      let kicks := (List.range slots.length).map (restrictKickWire W m K)
      preGs.map OracleLayer.gates ++ [.query slots'] ++
        (parallelZLayers kicks).map OracleLayer.gates ++
        (preGs.reverse.map List.reverse).map OracleLayer.gates

/-- Polylogarithmic-depth oracle-restriction compiler `restrictCircuit C π`: compiles a layered
quantum oracle circuit `C` and explicit restriction list `π` into a circuit on the same oracle
whose acceptance probability equals `C.acceptProb (restrictOracleList π O) x` and whose query
weights vanish on `π` and match `C|_π` outside `π`. -/
@[expose] def restrictCircuit (C : LayeredOracleCircuit) (π : List (List Bool × Bool)) :
    LayeredOracleCircuit :=
  let πm := π.filter fun p ↦ decide (p.1.length ≤ C.queryWidth)
  if πm.isEmpty then C
  else
    { width := C.width + C.maxParallelSlots * restrictSlotStride C.queryWidth πm.length
      queryWidth := C.queryWidth
      layers := C.layers.flatMap (restrictOracleLayer C.width C.queryWidth πm) }

lemma restrictSlotStride_eq (m K : ℕ) :
    restrictSlotStride m K =
      let Lk := Nat.clog 2 K; let Pk := cappedPow2 (2 * K + 2) Lk
      let Lm := Nat.clog 2 (m + 1); let Pm := cappedPow2 (2 * (m + 1) + 2) Lm
      let Lm2 := Nat.clog 2 (m + 2); let Pm2 := cappedPow2 (2 * (m + 2) + 2) Lm2
      (m + 1) * Pk + K * Pm + K * (max Lm 1 * Pm) + Pk + Pk +
        max Lk 1 * Pk + max Lk 1 * Pk + 1 + Pm2 + (m + 2) + 1 := rfl

lemma restrictSlotPreDepth_eq (m K : ℕ) :
    restrictSlotPreDepth m K =
      let Lk := Nat.clog 2 K; let Lm := Nat.clog 2 (m + 1); let Lm2 := Nat.clog 2 (m + 2)
      (Lk + 1) + 2 + max Lm 1 + 2 + (if Lk = 0 then 1 else 2 * Lk) + 2 + (Lm2 + 1) + 2 := rfl

lemma restrictOffQsMask_eq (m K : ℕ) :
    restrictOffQsMask m K =
      let Lk := Nat.clog 2 K; let Pk := cappedPow2 (2 * K + 2) Lk
      let Lm := Nat.clog 2 (m + 1); let Pm := cappedPow2 (2 * (m + 1) + 2) Lm
      let Lm2 := Nat.clog 2 (m + 2); let Pm2 := cappedPow2 (2 * (m + 2) + 2) Lm2
      (m + 1) * Pk + K * Pm + K * (max Lm 1 * Pm) + Pk + Pk +
        max Lk 1 * Pk + max Lk 1 * Pk + 1 + Pm2 := rfl

lemma restrictOffKick_eq (m K : ℕ) : restrictOffKick m K = restrictOffQsMask m K + (m + 2) := rfl

lemma restrictMaskedSlot_eq (W m K j : ℕ) :
    restrictMaskedSlot W m K j =
      let base := W + j * restrictSlotStride m K; let qsBase := base + restrictOffQsMask m K
      ((List.range (m + 1)).map (qsBase + ·), qsBase + (m + 1)) := rfl

lemma restrictKickWire_eq (W m K j : ℕ) :
    restrictKickWire W m K j = W + j * restrictSlotStride m K + restrictOffKick m K := rfl

lemma restrictOracleLayer_gates (W m : ℕ) (πm : List (List Bool × Bool)) (gs : List GateCode) :
    restrictOracleLayer W m πm (.gates gs) = [.gates gs] := rfl

lemma restrictOracleLayer_query (W m : ℕ) (πm : List (List Bool × Bool))
    (slots : List OracleSlot) :
    restrictOracleLayer W m πm (.query slots) =
      let K := πm.length; let stride := restrictSlotStride m K; let D := restrictSlotPreDepth m K
      let preGs := transposeBlocks D
        ((List.range slots.length).map fun j ↦
          slotRestrictPreLayers m πm (slots.getD j ([], 0)) (W + j * stride))
      let slots' := (List.range slots.length).map (restrictMaskedSlot W m K)
      let kicks := (List.range slots.length).map (restrictKickWire W m K)
      preGs.map OracleLayer.gates ++ [.query slots'] ++
        (parallelZLayers kicks).map OracleLayer.gates ++
        (preGs.reverse.map List.reverse).map OracleLayer.gates := rfl

lemma restrictCircuit_eq (C : LayeredOracleCircuit) (π : List (List Bool × Bool)) :
    restrictCircuit C π =
      let πm := π.filter fun p ↦ decide (p.1.length ≤ C.queryWidth)
      if πm.isEmpty then C
      else
        { width := C.width + C.maxParallelSlots * restrictSlotStride C.queryWidth πm.length
          queryWidth := C.queryWidth
          layers := C.layers.flatMap (restrictOracleLayer C.width C.queryWidth πm) } := rfl

/-! ### Part 4: Structural Bounds, Wire Support, and Well-Formedness -/

lemma two_pow_clog_le_two_mul_add_two (n : ℕ) :
    2 ^ Nat.clog 2 n ≤ 2 * n + 2 := by
  by_cases h : n ≤ 1
  · interval_cases n <;> decide
  · have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
      Nat.pow_pred_clog_lt_self (b := 2) (x := n) (by omega)
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      conv_lhs => rw [show Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 by omega, pow_succ]
      ring
    omega

lemma length_slotRestrictPreLayers (m : ℕ) (πm : List (List Bool × Bool))
    (s : OracleSlot) (base : ℕ) :
    (slotRestrictPreLayers m πm s base).length = restrictSlotPreDepth m πm.length := by
  unfold slotRestrictPreLayers restrictSlotPreDepth
  simp only [List.length_append, List.length_cons, List.length_nil, length_transposeBlocks,
    length_fanOutTreeLayers]

lemma length_restrictOracleLayer_gates (W m : ℕ) (πm : List (List Bool × Bool))
    (gs : List GateCode) :
    (restrictOracleLayer W m πm (.gates gs)).length = 1 := rfl

lemma length_restrictOracleLayer_query (W m : ℕ) (πm : List (List Bool × Bool))
    (slots : List OracleSlot) :
    (restrictOracleLayer W m πm (.query slots)).length =
      2 * restrictSlotPreDepth m πm.length + 4 := by
  unfold restrictOracleLayer
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
    List.length_reverse, length_transposeBlocks, length_parallelZLayers]
  omega

lemma queryWidth_restrictCircuit (C : LayeredOracleCircuit) (π : List (List Bool × Bool)) :
    (restrictCircuit C π).queryWidth = C.queryWidth := by
  unfold restrictCircuit; dsimp only; split_ifs <;> rfl

lemma queryRounds_restrictCircuit (C : LayeredOracleCircuit) (π : List (List Bool × Bool)) :
    (restrictCircuit C π).queryRounds = C.queryRounds := by
  rw [LayeredOracleCircuit.queryRounds_eq, LayeredOracleCircuit.queryRounds_eq]
  unfold restrictCircuit
  dsimp only
  split_ifs with hemp
  · rfl
  · dsimp only
    have hcount : ∀ ls : List OracleLayer,
        (ls.flatMap (restrictOracleLayer C.width C.queryWidth
          (π.filter fun p ↦ decide (p.1.length ≤ C.queryWidth)))).countP OracleLayer.isQuery =
          ls.countP OracleLayer.isQuery := fun ls ↦ by
      induction ls with
      | nil => rfl
      | cons L rest ih =>
        rw [List.flatMap_cons, List.countP_append, ih, List.countP_cons]
        cases L with
        | gates gs => simp [restrictOracleLayer]
        | query slots =>
          have h0 : ∀ gs : List (List GateCode),
              (gs.map OracleLayer.gates).countP OracleLayer.isQuery = 0 := fun gs ↦ by
            rw [List.countP_eq_zero]
            intro L' hL'; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hL'; simp
          simp only [restrictOracleLayer, List.countP_append, List.countP_cons, List.countP_nil,
            h0, OracleLayer.isQuery_query, ↓reduceIte]
          omega
    exact hcount C.layers

lemma maxParallelSlots_restrictCircuit (C : LayeredOracleCircuit) (π : List (List Bool × Bool)) :
    (restrictCircuit C π).maxParallelSlots = C.maxParallelSlots := by
  rw [LayeredOracleCircuit.maxParallelSlots_eq, LayeredOracleCircuit.maxParallelSlots_eq]
  unfold restrictCircuit
  dsimp only
  split_ifs with hemp
  · rfl
  · dsimp only
    let πm := π.filter fun p ↦ decide (p.1.length ≤ C.queryWidth)
    have hfold : ∀ {f : ℕ → OracleLayer → ℕ},
        (∀ a gs, f a (.gates gs) = a) →
        (∀ a sl, f a (.query sl) = max a sl.length) →
        ∀ (ls : List OracleLayer) (acc : ℕ),
          (ls.flatMap (restrictOracleLayer C.width C.queryWidth πm)).foldl f acc =
            ls.foldl f acc := by
      intro f hf_g hf_q ls
      have hgm : ∀ (gs : List (List GateCode)) (a : ℕ),
          (gs.map OracleLayer.gates).foldl f a = a := fun gs ↦ by
        induction gs with
        | nil => intro _; rfl
        | cons g rest ih => intro a; simp [hf_g, ih]
      induction ls with
      | nil => intro _; rfl
      | cons L rest ih =>
        intro acc
        rw [List.flatMap_cons, List.foldl_append, List.foldl_cons]
        cases L with
        | gates gs =>
          simp only [restrictOracleLayer, List.foldl_cons, List.foldl_nil, hf_g]
          exact ih acc
        | query slots =>
          simp only [restrictOracleLayer, List.foldl_append, List.foldl_cons, List.foldl_nil,
            hgm, hf_q, List.length_map, List.length_range]
          exact ih (max acc slots.length)
    exact hfold (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) C.layers 0

lemma depth_restrictCircuit_le (C : LayeredOracleCircuit) (π : List (List Bool × Bool)) :
    (restrictCircuit C π).depth ≤
      C.depth + C.queryRounds *
        (6 * Nat.clog 2 (π.length + 1) + 4 * Nat.clog 2 (C.queryWidth + 2) + 28) := by
  rw [LayeredOracleCircuit.depth_eq, LayeredOracleCircuit.depth_eq,
    LayeredOracleCircuit.queryRounds_eq]
  unfold restrictCircuit
  dsimp only
  split_ifs with hemp
  · omega
  · dsimp only
    set πm := π.filter fun p ↦ decide (p.1.length ≤ C.queryWidth)
    have hK_le : πm.length ≤ π.length := List.length_filter_le _ _
    have hpre_le : 2 * restrictSlotPreDepth C.queryWidth πm.length + 4 ≤
        6 * Nat.clog 2 (π.length + 1) + 4 * Nat.clog 2 (C.queryWidth + 2) + 28 := by
      unfold restrictSlotPreDepth
      dsimp only
      have hLk : Nat.clog 2 πm.length ≤ Nat.clog 2 (π.length + 1) :=
        Nat.clog_mono_right 2 (by omega)
      have hLm : Nat.clog 2 (C.queryWidth + 1) ≤ Nat.clog 2 (C.queryWidth + 2) :=
        Nat.clog_mono_right 2 (by omega)
      split_ifs <;> omega
    have hlen : ∀ ls : List OracleLayer,
        (ls.flatMap (restrictOracleLayer C.width C.queryWidth πm)).length ≤
          ls.length + ls.countP OracleLayer.isQuery *
            (2 * restrictSlotPreDepth C.queryWidth πm.length + 4) := fun ls ↦ by
      induction ls with
      | nil => simp
      | cons L rest ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, List.countP_cons]
        cases L with
        | gates gs =>
          rw [length_restrictOracleLayer_gates, OracleLayer.isQuery_gates]
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
        | query slots =>
          rw [length_restrictOracleLayer_query, OracleLayer.isQuery_query]
          simp only [↓reduceIte, Nat.add_mul, one_mul]; omega
    exact (hlen C.layers).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hpre_le) _)

/-- Every wire touched by `fanOutTreeLayers cap src dstBase L` is either `src` or in
`[dstBase, dstBase + 2 ^ L)`. -/
lemma mem_gateCodeWires_fanOutTreeLayers {cap src dstBase L : ℕ}
    (hcap : 2 ^ L ≤ cap) {l : List GateCode} (hl : l ∈ fanOutTreeLayers cap src dstBase L)
    {g : GateCode} (hg : g ∈ l) {w : ℕ} (hw : w ∈ gateCodeWires g) :
    w = src ∨ (dstBase ≤ w ∧ w < dstBase + 2 ^ L) := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
  simp only [fanOutTreeLayers_eq, List.mem_cons, List.mem_map, List.mem_range] at hl
  rcases hl with rfl | ⟨r, hr, rfl⟩
  · rcases List.mem_singleton.mp hg with rfl
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inr ⟨le_rfl, by omega⟩
    · exact Or.inl rfl
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj' := List.mem_range.mp hj
    have hpr : cappedPow2 cap r = 2 ^ r := by
      rw [cappedPow2_eq, min_eq_right
        (le_trans (Nat.pow_le_pow_right (by norm_num) hr.le) hcap)]
    rw [hpr] at hj' hw
    have h2 : 2 * 2 ^ r ≤ 2 ^ L := by
      calc 2 * 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ, mul_comm]
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hr
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> exact Or.inr ⟨by omega, by omega⟩

private lemma mem_gateCodeWires_binTreeWire {inBase ancBase L r j : ℕ}
    (hr : r < L) (hj : j < 2 ^ L) :
    (inBase ≤ binTreeWire inBase ancBase (2 ^ L) r j ∧
      binTreeWire inBase ancBase (2 ^ L) r j < inBase + 2 ^ L) ∨
    (ancBase ≤ binTreeWire inBase ancBase (2 ^ L) r j ∧
      binTreeWire inBase ancBase (2 ^ L) r j < ancBase + max L 1 * 2 ^ L) := by
  simp only [binTreeWire_eq]
  split_ifs with hr0
  · exact Or.inl ⟨by omega, by omega⟩
  · right
    have hmul : (r - 1 + 1) * 2 ^ L ≤ max L 1 * 2 ^ L :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hmul
    exact ⟨by omega, by omega⟩

/-- Every wire touched by `andTreeLayers cap inBase ancBase L` lies in
`[inBase, inBase + 2 ^ L)` or `[ancBase, ancBase + max L 1 * 2 ^ L)`. -/
lemma mem_gateCodeWires_andTreeLayers {cap inBase ancBase L : ℕ}
    (hcap : 2 ^ L ≤ cap) {l : List GateCode} (hl : l ∈ andTreeLayers cap inBase ancBase L)
    {g : GateCode} (hg : g ∈ l) {w : ℕ} (hw : w ∈ gateCodeWires g) :
    (inBase ≤ w ∧ w < inBase + 2 ^ L) ∨ (ancBase ≤ w ∧ w < ancBase + max L 1 * 2 ^ L) := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
  simp only [andTreeLayers_eq] at hl
  split_ifs at hl with h0
  · subst h0
    rcases List.mem_singleton.mp hl with rfl
    rcases List.mem_singleton.mp hg with rfl
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inr ⟨le_rfl, by simp⟩
    · exact Or.inl ⟨le_rfl, by simp⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    have hr' := List.mem_range.mp hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj' := List.mem_range.mp hj
    have hstr : cappedPow2 cap L = 2 ^ L := by rw [cappedPow2_eq, min_eq_right hcap]
    have hp : cappedPow2 cap (L - 1 - r) = 2 ^ (L - 1 - r) := by
      rw [cappedPow2_eq, min_eq_right
        (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hcap)]
    rw [hstr] at hw
    rw [hp] at hj'
    have h2p : 2 * 2 ^ (L - 1 - r) ≤ 2 ^ L := by
      calc 2 * 2 ^ (L - 1 - r) = 2 ^ (L - 1 - r + 1) := by rw [pow_succ, mul_comm]
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · right
      have hmul : (r + 1) * 2 ^ L ≤ max L 1 * 2 ^ L := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hmul
      exact ⟨by omega, by omega⟩
    · exact mem_gateCodeWires_binTreeWire hr' (by omega)
    · exact mem_gateCodeWires_binTreeWire hr' (by omega)

/-- Every wire touched by `xorTreeLayers cap inBase ancBase L` lies in
`[inBase, inBase + 2 ^ L)` or `[ancBase, ancBase + max L 1 * 2 ^ L)`. -/
lemma mem_gateCodeWires_xorTreeLayers {cap inBase ancBase L : ℕ}
    (hcap : 2 ^ L ≤ cap) {l : List GateCode} (hl : l ∈ xorTreeLayers cap inBase ancBase L)
    {g : GateCode} (hg : g ∈ l) {w : ℕ} (hw : w ∈ gateCodeWires g) :
    (inBase ≤ w ∧ w < inBase + 2 ^ L) ∨ (ancBase ≤ w ∧ w < ancBase + max L 1 * 2 ^ L) := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
  simp only [xorTreeLayers_eq] at hl
  split_ifs at hl with h0
  · subst h0
    rcases List.mem_singleton.mp hl with rfl
    rcases List.mem_singleton.mp hg with rfl
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inr ⟨le_rfl, by simp⟩
    · exact Or.inl ⟨le_rfl, by simp⟩
  · obtain ⟨r, hr, hl'⟩ := List.mem_flatMap.mp hl
    have hr' := List.mem_range.mp hr
    have hstr : cappedPow2 cap L = 2 ^ L := by rw [cappedPow2_eq, min_eq_right hcap]
    have hp : cappedPow2 cap (L - 1 - r) = 2 ^ (L - 1 - r) := by
      rw [cappedPow2_eq, min_eq_right
        (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hcap)]
    have h2p : 2 * 2 ^ (L - 1 - r) ≤ 2 ^ L := by
      calc 2 * 2 ^ (L - 1 - r) = 2 ^ (L - 1 - r + 1) := by rw [pow_succ, mul_comm]
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl <;> (
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      have hj' := List.mem_range.mp hj
      rw [hstr] at hw
      rw [hp] at hj'
      simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · right
        have hmul : (r + 1) * 2 ^ L ≤ max L 1 * 2 ^ L := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at hmul
        exact ⟨by omega, by omega⟩
      · exact mem_gateCodeWires_binTreeWire hr' (by omega))

lemma binTreeOutWire_bounds (ancBase stride L : ℕ) (hstr : 1 ≤ stride) :
    ancBase ≤ binTreeOutWire ancBase stride L ∧
      binTreeOutWire ancBase stride L < ancBase + max L 1 * stride := by
  simp only [binTreeOutWire_eq]
  split_ifs with h0
  · subst h0; simp; omega
  · have hmul : (L - 1 + 1) * stride ≤ max L 1 * stride := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hmul
    exact ⟨by omega, by omega⟩

private lemma restrictSlot_params (m K : ℕ) (hK : 1 ≤ K) :
    let Lk := Nat.clog 2 K; let capK := 2 * K + 2; let Pk := cappedPow2 capK Lk
    let Lm := Nat.clog 2 (m + 1); let capM := 2 * (m + 1) + 2; let Pm := cappedPow2 capM Lm
    let Lm2 := Nat.clog 2 (m + 2); let capM2 := 2 * (m + 2) + 2; let Pm2 := cappedPow2 capM2 Lm2
    2 ^ Lk ≤ capK ∧ 2 ^ Lm ≤ capM ∧ 2 ^ Lm2 ≤ capM2 ∧
      Pk = 2 ^ Lk ∧ Pm = 2 ^ Lm ∧ Pm2 = 2 ^ Lm2 ∧
      K ≤ Pk ∧ m + 1 ≤ Pm ∧ m + 2 ≤ Pm2 ∧ 1 ≤ Pk ∧ 1 ≤ Pm ∧ 1 ≤ Pm2 := by
  have aux : ∀ n, 2 ^ Nat.clog 2 n ≤ 2 * n + 2 ∧
      cappedPow2 (2 * n + 2) (Nat.clog 2 n) = 2 ^ Nat.clog 2 n ∧
      n ≤ cappedPow2 (2 * n + 2) (Nat.clog 2 n) := fun n ↦ by
    have h1 := two_pow_clog_le_two_mul_add_two n
    have h2 : cappedPow2 (2 * n + 2) (Nat.clog 2 n) = 2 ^ Nat.clog 2 n := by
      rw [cappedPow2_eq, min_eq_right h1]
    exact ⟨h1, h2, by rw [h2]; exact Nat.le_pow_clog one_lt_two n⟩
  obtain ⟨h1, h4, h7⟩ := aux K; obtain ⟨h2, h5, h8⟩ := aux (m + 1)
  obtain ⟨h3, h6, h9⟩ := aux (m + 2)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, by omega, by omega, by omega⟩

/-- Every wire touched by `slotRestrictPreLayers m πm s base` lies in `(s.2 :: s.1)` or inside
the slot's ancilla bank `[base, base + restrictSlotStride m πm.length)`. -/
lemma mem_gateCodeWires_slotRestrictPreLayers {m : ℕ} {πm : List (List Bool × Bool)}
    {s : OracleSlot} {base : ℕ} (hK : 1 ≤ πm.length) (hslen : s.1.length = m + 1)
    {l : List GateCode} (hl : l ∈ slotRestrictPreLayers m πm s base)
    {g : GateCode} (hg : g ∈ l) {w : ℕ} (hw : w ∈ gateCodeWires g) :
    w ∈ s.2 :: s.1 ∨ (base ≤ w ∧ w < base + restrictSlotStride m πm.length) := by
  unfold slotRestrictPreLayers at hl; unfold restrictSlotStride; dsimp only at hl ⊢
  set K := πm.length; set Lk := Nat.clog 2 K; set capK := 2 * K + 2; set Pk := cappedPow2 capK Lk
  set Lm := Nat.clog 2 (m + 1); set capM := 2 * (m + 1) + 2; set Pm := cappedPow2 capM Lm
  set Lm2 := Nat.clog 2 (m + 2); set capM2 := 2 * (m + 2) + 2; set Pm2 := cappedPow2 capM2 Lm2
  obtain ⟨(hcapK : 2 ^ Lk ≤ capK), (hcapM : 2 ^ Lm ≤ capM), (hcapM2 : 2 ^ Lm2 ≤ capM2),
      (hPk : Pk = 2 ^ Lk), (hPm : Pm = 2 ^ Lm), (hPm2 : Pm2 = 2 ^ Lm2),
      (hKPk : K ≤ Pk), (hmPm : m + 1 ≤ Pm), (hm2Pm2 : m + 2 ≤ Pm2),
      (hPk1 : 1 ≤ Pk), (hPm1 : 1 ≤ Pm), (hPm21 : 1 ≤ Pm2)⟩ := restrictSlot_params m K hK
  have hqs_mem : ∀ b < m + 1, s.1.getD b 0 ∈ s.2 :: s.1 := fun b hb ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.mem_cons_of_mem _ (List.getElem_mem _)
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with ((((((h | (rfl | rfl)) | h) | (rfl | rfl)) | h) | (rfl | rfl)) | h) | (rfl | rfl)
  · obtain ⟨B, hB, l', hl', hgl⟩ := mem_gateCodeWires_of_mem_transposeBlocks h hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
    have hb' := List.mem_range.mp hb
    rcases mem_gateCodeWires_fanOutTreeLayers hcapK hl' hgl hw with rfl | hrange
    · exact Or.inl (hqs_mem b hb')
    · right
      have h1 : (b + 1) * Pk ≤ (m + 1) * Pk := Nat.mul_le_mul_right _ hb'
      rw [Nat.add_mul, one_mul] at h1
      rw [← hPk] at hrange; omega
  · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hg
    have hidx' := List.mem_range.mp hidx
    have hq_lt : idx / (m + 1) < K := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hr_lt : idx % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    right
    rcases hw with rfl | rfl
    · have h1 : (idx / (m + 1) + 1) * Pm ≤ K * Pm := Nat.mul_le_mul_right _ hq_lt
      rw [Nat.add_mul, one_mul] at h1
      omega
    · have h1 : (idx % (m + 1) + 1) * Pk ≤ (m + 1) * Pk := Nat.mul_le_mul_right _ hr_lt
      rw [Nat.add_mul, one_mul] at h1
      have h0 : 0 ≤ idx / (m + 1) := Nat.zero_le _
      exact ⟨by omega, by omega⟩
  · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hg
    have hidx' := List.mem_range.mp (List.mem_filter.mp hidx).1
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    right; omega
  · obtain ⟨B, hB, l', hl', hgl⟩ := mem_gateCodeWires_of_mem_transposeBlocks h hg
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hB
    have hk' := List.mem_range.mp hk
    right
    rcases mem_gateCodeWires_andTreeLayers hcapM hl' hgl hw with h1 | h2
    · have hmul : (k + 1) * Pm ≤ K * Pm := Nat.mul_le_mul_right _ hk'
      rw [Nat.add_mul, one_mul] at hmul
      rw [← hPm] at h1; omega
    · have hmul : (k + 1) * (max Lm 1 * Pm) ≤ K * (max Lm 1 * Pm) :=
        Nat.mul_le_mul_right _ hk'
      rw [Nat.add_mul, one_mul] at hmul
      rw [← hPm] at h2; omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
    have hk' := List.mem_range.mp hk
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    right
    rcases hw with rfl | rfl
    · omega
    · have hbw := binTreeOutWire_bounds
        (base + ((m + 1) * Pk + K * Pm) + k * (max Lm 1 * Pm)) Pm Lm hPm1
      have hmul : (k + 1) * (max Lm 1 * Pm) ≤ K * (max Lm 1 * Pm) := Nat.mul_le_mul_right _ hk'
      rw [Nat.add_mul, one_mul] at hmul
      omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
    have hk' := List.mem_range.mp (List.mem_filter.mp hk).1
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    right
    rcases hw with rfl | rfl
    · omega
    · have hbw := binTreeOutWire_bounds
        (base + ((m + 1) * Pk + K * Pm) + k * (max Lm 1 * Pm)) Pm Lm hPm1
      have hmul : (k + 1) * (max Lm 1 * Pm) ≤ K * (max Lm 1 * Pm) := Nat.mul_le_mul_right _ hk'
      rw [Nat.add_mul, one_mul] at hmul
      omega
  · obtain ⟨B, hB, l', hl', hgl⟩ := mem_gateCodeWires_of_mem_transposeBlocks h hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    right
    rcases hB with rfl | rfl
    · rcases mem_gateCodeWires_xorTreeLayers hcapK hl' hgl hw with h1 | h2
      · rw [← hPk] at h1; omega
      · rw [← hPk] at h2; omega
    · rcases mem_gateCodeWires_xorTreeLayers hcapK hl' hgl hw with h1 | h2
      · rw [← hPk] at h1; omega
      · rw [← hPk] at h2; omega
  · rcases List.mem_singleton.mp hg with rfl
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    right
    rcases hw with rfl | rfl
    · omega
    · have hbw := binTreeOutWire_bounds
        (base + ((m + 1) * Pk + K * Pm + K * (max Lm 1 * Pm) + Pk + Pk)) Pk Lk hPk1
      omega
  · rcases List.mem_singleton.mp hg with rfl
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; right; omega
  · right
    rcases mem_gateCodeWires_fanOutTreeLayers hcapM2 h hg hw with rfl | hrange
    · omega
    · rw [← hPm2] at hrange; omega
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
    have hb' := List.mem_range.mp hb
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · right; omega
    · left
      split_ifs with hbm
      · exact hqs_mem b hbm
      · exact List.mem_cons_self ..
    · right; omega
  · rcases List.mem_singleton.mp hg with rfl
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · right; omega
    · exact Or.inl (List.mem_cons_self ..)
    · right
      have hbw := binTreeOutWire_bounds
        (base + ((m + 1) * Pk + K * Pm + K * (max Lm 1 * Pm) + Pk + Pk + max Lk 1 * Pk))
        Pk Lk hPk1
      omega

private lemma nat_div_mod_inj {d a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ < d) (h₂ : a₂ < d)
    (heq : a₁ + b₁ * d = a₂ + b₂ * d) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hd : 0 < d := by omega
  have hm := congrArg (· % d) heq
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at hm
  have hq := congrArg (· / d) heq
  rw [Nat.add_mul_div_right _ _ hd, Nat.add_mul_div_right _ _ hd,
    Nat.div_eq_of_lt h₁, Nat.div_eq_of_lt h₂, zero_add, zero_add] at hq
  exact ⟨hm, hq⟩

/-- Well-formedness and classicality of every layer in `slotRestrictPreLayers`. -/
lemma isClassical_slotRestrictPreLayers {totalW m : ℕ} {πm : List (List Bool × Bool)}
    {s : OracleSlot} {base : ℕ} (hK : 1 ≤ πm.length) (hslen : s.1.length = m + 1)
    (hsnd : (s.2 :: s.1).Nodup) (hslt : ∀ q ∈ s.2 :: s.1, q < base)
    (hbase : base + restrictSlotStride m πm.length ≤ totalW) :
    (∀ l ∈ slotRestrictPreLayers m πm s base, WellFormedGateLayer totalW l) ∧
    (∀ l ∈ slotRestrictPreLayers m πm s base, ∀ g ∈ l, g.1 = false) := by
  unfold slotRestrictPreLayers
  unfold restrictSlotStride at hbase
  dsimp only at hbase ⊢
  set K := πm.length; set Lk := Nat.clog 2 K; set capK := 2 * K + 2; set Pk := cappedPow2 capK Lk
  set Lm := Nat.clog 2 (m + 1); set capM := 2 * (m + 1) + 2; set Pm := cappedPow2 capM Lm
  set Lm2 := Nat.clog 2 (m + 2); set capM2 := 2 * (m + 2) + 2; set Pm2 := cappedPow2 capM2 Lm2
  obtain ⟨(hcapK : 2 ^ Lk ≤ capK), (hcapM : 2 ^ Lm ≤ capM), (hcapM2 : 2 ^ Lm2 ≤ capM2),
      (hPk : Pk = 2 ^ Lk), (hPm : Pm = 2 ^ Lm), (hPm2 : Pm2 = 2 ^ Lm2),
      (hKPk : K ≤ Pk), (hmPm : m + 1 ≤ Pm), (hm2Pm2 : m + 2 ≤ Pm2),
      (hPk1 : 1 ≤ Pk), (hPm1 : 1 ≤ Pm), (hPm21 : 1 ≤ Pm2)⟩ := restrictSlot_params m K hK
  set offEq := (m + 1) * Pk; set offAnd := offEq + K * Pm; set andSz := max Lm 1 * Pm
  set offHitIn := offAnd + K * andSz; set offValIn := offHitIn + Pk; set offXorHit := offValIn + Pk
  set xorSz := max Lk 1 * Pk; set offXorVal := offXorHit + xorSz
  set xorD := if Lk = 0 then 1 else 2 * Lk
  have hqs_lt : ∀ b < m + 1, s.1.getD b 0 < base := fun b hb ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hslt _ (List.mem_cons_of_mem _ (List.getElem_mem _))
  have hph_lt : s.2 < base := hslt _ (List.mem_cons_self ..)
  have hqs_inj : ∀ b₁ < m + 1, ∀ b₂ < m + 1, s.1.getD b₁ 0 = s.1.getD b₂ 0 → b₁ = b₂ := by
    intro b₁ hb₁ b₂ hb₂ heq
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at heq
    exact (List.Nodup.getElem_inj_iff (List.nodup_cons.mp hsnd).2).mp heq
  have hqs_ne_ph : ∀ b < m + 1, s.1.getD b 0 ≠ s.2 := fun b hb heq ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)] at heq
    exact (List.nodup_cons.mp hsnd).1 (heq ▸ List.getElem_mem _)
  -- Stage 1: `fanQs`
  have hfan_wf : ∀ l ∈ transposeBlocks (Lk + 1)
      ((List.range (m + 1)).map fun b ↦ fanOutTreeLayers capK (s.1.getD b 0) (base + b * Pk) Lk),
      WellFormedGateLayer totalW l := by
    refine wellFormed_transposeBlocks (fun B hB l hl ↦ ?_) ?_
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
      have hb' := List.mem_range.mp hb
      have h1 : (b + 1) * Pk ≤ (m + 1) * Pk := Nat.mul_le_mul_right _ hb'
      rw [Nat.add_mul, one_mul] at h1
      exact (isClassical_fanOutTreeLayers (m := totalW) hcapK (by have := hqs_lt b hb'; omega)
        (by rw [← hPk]; omega) (Or.inl (by have := hqs_lt b hb'; omega))).1 l hl
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {b₁ b₂} hb₁ hb₂ hne ↦ ?_) List.nodup_range
      have hb₁' := List.mem_range.mp hb₁; have hb₂' := List.mem_range.mp hb₂
      intro l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
      have h1 := mem_gateCodeWires_fanOutTreeLayers hcapK hl₁ hg₁ hw₁
      have h2 := mem_gateCodeWires_fanOutTreeLayers hcapK hl₂ hg₂ hw₂
      rw [← hPk] at h1 h2
      rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
      · exact hne (hqs_inj b₁ hb₁' b₂ hb₂' h2)
      · have := hqs_lt b₁ hb₁'; omega
      · have := hqs_lt b₂ hb₂'; omega
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (b₁ + 1) * Pk ≤ b₂ * Pk := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, one_mul] at this; omega
        · have : (b₂ + 1) * Pk ≤ b₁ * Pk := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, one_mul] at this; omega
  have hfan_cl : ∀ l ∈ transposeBlocks (Lk + 1)
      ((List.range (m + 1)).map fun b ↦ fanOutTreeLayers capK (s.1.getD b 0) (base + b * Pk) Lk),
      ∀ g ∈ l, g.1 = false := by
    refine classical_transposeBlocks fun B hB l hl g hg ↦ ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
    have hb' := List.mem_range.mp hb
    have h1 : (b + 1) * Pk ≤ (m + 1) * Pk := Nat.mul_le_mul_right _ hb'
    rw [Nat.add_mul, one_mul] at h1
    exact (isClassical_fanOutTreeLayers (m := totalW) hcapK (by have := hqs_lt b hb'; omega)
      (by rw [← hPk]; omega) (Or.inl (by have := hqs_lt b hb'; omega))).2 l hl g hg
  -- Stage 4: `andStage`
  have hand_wf : ∀ l ∈ transposeBlocks (max Lm 1)
      ((List.range K).map fun k ↦
        andTreeLayers capM (base + offEq + k * Pm) (base + offAnd + k * andSz) Lm),
      WellFormedGateLayer totalW l := by
    refine wellFormed_transposeBlocks (fun B hB l hl ↦ ?_) ?_
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hB
      have hk' := List.mem_range.mp hk
      have h1 : (k + 1) * Pm ≤ K * Pm := Nat.mul_le_mul_right _ hk'
      have h2 : (k + 1) * andSz ≤ K * andSz := Nat.mul_le_mul_right _ hk'
      rw [Nat.add_mul, one_mul] at h1 h2
      exact (isClassical_andTreeLayers (m := totalW) hcapM (by rw [← hPm]; omega)
        (by rw [← hPm]; omega) (Or.inl (by rw [← hPm]; omega))).1 l hl
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {k₁ k₂} hk₁ hk₂ hne ↦ ?_) List.nodup_range
      have hk₁' := List.mem_range.mp hk₁; have hk₂' := List.mem_range.mp hk₂
      intro l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
      have h1 := mem_gateCodeWires_andTreeLayers hcapM hl₁ hg₁ hw₁
      have h2 := mem_gateCodeWires_andTreeLayers hcapM hl₂ hg₂ hw₂
      rw [← hPm] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (k₁ + 1) * Pm ≤ k₂ * Pm := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, one_mul] at this; omega
        · have : (k₂ + 1) * Pm ≤ k₁ * Pm := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, one_mul] at this; omega
      · have : (k₁ + 1) * Pm ≤ K * Pm := Nat.mul_le_mul_right _ hk₁'
        rw [Nat.add_mul, one_mul] at this; omega
      · have : (k₂ + 1) * Pm ≤ K * Pm := Nat.mul_le_mul_right _ hk₂'
        rw [Nat.add_mul, one_mul] at this; omega
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (k₁ + 1) * andSz ≤ k₂ * andSz := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, one_mul] at this; omega
        · have : (k₂ + 1) * andSz ≤ k₁ * andSz := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, one_mul] at this; omega
  have hand_cl : ∀ l ∈ transposeBlocks (max Lm 1)
      ((List.range K).map fun k ↦
        andTreeLayers capM (base + offEq + k * Pm) (base + offAnd + k * andSz) Lm),
      ∀ g ∈ l, g.1 = false := by
    refine classical_transposeBlocks fun B hB l hl g hg ↦ ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hB
    have hk' := List.mem_range.mp hk
    have h1 : (k + 1) * Pm ≤ K * Pm := Nat.mul_le_mul_right _ hk'
    have h2 : (k + 1) * andSz ≤ K * andSz := Nat.mul_le_mul_right _ hk'
    rw [Nat.add_mul, one_mul] at h1 h2
    exact (isClassical_andTreeLayers (m := totalW) hcapM (by rw [← hPm]; omega)
      (by rw [← hPm]; omega) (Or.inl (by rw [← hPm]; omega))).2 l hl g hg
  -- Stage 7: `xorStage`
  have hxor_wf : ∀ l ∈ transposeBlocks xorD
      [ xorTreeLayers capK (base + offHitIn) (base + offXorHit) Lk,
        xorTreeLayers capK (base + offValIn) (base + offXorVal) Lk ],
      WellFormedGateLayer totalW l := by
    refine wellFormed_transposeBlocks (fun B hB l hl ↦ ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact (isClassical_xorTreeLayers (m := totalW) hcapK (by rw [← hPk]; omega)
          (by rw [← hPk]; omega) (Or.inl (by rw [← hPk]; omega))).1 l hl
      · exact (isClassical_xorTreeLayers (m := totalW) hcapK (by rw [← hPk]; omega)
          (by rw [← hPk]; omega) (Or.inl (by rw [← hPk]; omega))).1 l hl
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
      simp only [List.mem_singleton, forall_eq]
      intro l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
      have h1 := mem_gateCodeWires_xorTreeLayers hcapK hl₁ hg₁ hw₁
      have h2 := mem_gateCodeWires_xorTreeLayers hcapK hl₂ hg₂ hw₂
      rw [← hPk] at h1 h2
      omega
  have hxor_cl : ∀ l ∈ transposeBlocks xorD
      [ xorTreeLayers capK (base + offHitIn) (base + offXorHit) Lk,
        xorTreeLayers capK (base + offValIn) (base + offXorVal) Lk ],
      ∀ g ∈ l, g.1 = false := by
    refine classical_transposeBlocks fun B hB l hl g hg ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact (isClassical_xorTreeLayers (m := totalW) hcapK (by rw [← hPk]; omega)
        (by rw [← hPk]; omega) (Or.inl (by rw [← hPk]; omega))).2 l hl g hg
    · exact (isClassical_xorTreeLayers (m := totalW) hcapK (by rw [← hPk]; omega)
        (by rw [← hPk]; omega) (Or.inl (by rw [← hPk]; omega))).2 l hl g hg
  -- Helper: injectivity of `binTreeOutWire` across `k < K`
  have hhit_inj : ∀ k₁ < K, ∀ k₂ < K,
      binTreeOutWire (base + offAnd + k₁ * andSz) Pm Lm =
        binTreeOutWire (base + offAnd + k₂ * andSz) Pm Lm → k₁ = k₂ := by
    intro k₁ _ k₂ _ heq
    have h1 := binTreeOutWire_bounds (base + offAnd + k₁ * andSz) Pm Lm hPm1
    have h2 := binTreeOutWire_bounds (base + offAnd + k₂ * andSz) Pm Lm hPm1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k₁ + 1) * andSz ≤ k₂ * andSz := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, one_mul] at this; omega
    · have : (k₂ + 1) * andSz ≤ k₁ * andSz := Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, one_mul] at this; omega
  have hhit_lt : ∀ k < K, binTreeOutWire (base + offAnd + k * andSz) Pm Lm < base + offHitIn := by
    intro k hk
    have h1 := binTreeOutWire_bounds (base + offAnd + k * andSz) Pm Lm hPm1
    have hmul : (k + 1) * andSz ≤ K * andSz := Nat.mul_le_mul_right _ hk
    rw [Nat.add_mul, one_mul] at hmul; omega
  have hhit_ge : ∀ k < K, base + offAnd ≤ binTreeOutWire (base + offAnd + k * andSz) Pm Lm := by
    intro k _
    have h1 := binTreeOutWire_bounds (base + offAnd + k * andSz) Pm Lm hPm1; omega
  have hany_bounds := binTreeOutWire_bounds (base + offXorHit) Pk Lk hPk1
  have hval_bounds := binTreeOutWire_bounds (base + offXorVal) Pk Lk hPk1
  constructor
  · intro l hl
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with ((((((h | (rfl | rfl)) | h) | (rfl | rfl)) | h) | (rfl | rfl)) | h) | (rfl | rfl)
    · exact hfan_wf l h
    · refine wellFormedGateLayer_cnot_range (fun idx hidx ↦ ?_) (fun idx hidx ↦ ?_)
        (fun i hi j hj heq ↦ ?_) (fun i hi j hj heq ↦ ?_) (fun i hi j hj ↦ ?_)
      · have hq : idx / (m + 1) < K := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hr : idx % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
        have h1 : (idx / (m + 1) + 1) * Pm ≤ K * Pm := Nat.mul_le_mul_right _ hq
        rw [Nat.add_mul, one_mul] at h1; omega
      · have hq : idx / (m + 1) < K := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hr : idx % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
        have h1 : (idx % (m + 1) + 1) * Pk ≤ (m + 1) * Pk := Nat.mul_le_mul_right _ hr
        rw [Nat.add_mul, one_mul] at h1; omega
      · have hr1 : i % (m + 1) < Pm := lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos m)) hmPm
        have hr2 : j % (m + 1) < Pm := lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos m)) hmPm
        obtain ⟨hm_eq, hq_eq⟩ := nat_div_mod_inj hr1 hr2
          (by omega : i % (m + 1) + i / (m + 1) * Pm = j % (m + 1) + j / (m + 1) * Pm)
        rw [← Nat.div_add_mod i (m + 1), ← Nat.div_add_mod j (m + 1), hq_eq, hm_eq]
      · have hq1 : i / (m + 1) < Pk := lt_of_lt_of_le
          (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) hKPk
        have hq2 : j / (m + 1) < Pk := lt_of_lt_of_le
          (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) hKPk
        obtain ⟨hq_eq, hm_eq⟩ := nat_div_mod_inj hq1 hq2
          (by omega : i / (m + 1) + i % (m + 1) * Pk = j / (m + 1) + j % (m + 1) * Pk)
        rw [← Nat.div_add_mod i (m + 1), ← Nat.div_add_mod j (m + 1), hq_eq, hm_eq]
      · have hq : j / (m + 1) < K := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hr : j % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
        have h1 : (j % (m + 1) + 1) * Pk ≤ (m + 1) * Pk := Nat.mul_le_mul_right _ hr
        rw [Nat.add_mul, one_mul] at h1; omega
    · exact wellFormedGateLayer_not_list (List.nodup_range.filter _)
        (fun idx hidx ↦ by have := List.mem_range.mp (List.mem_filter.mp hidx).1; omega)
        (fun _ _ _ _ h ↦ by omega)
    · exact hand_wf l h
    · exact wellFormedGateLayer_cnot_range
        (fun k hk ↦ by omega)
        (fun k hk ↦ by have := hhit_lt k hk; omega)
        (fun i _ j _ h ↦ by omega)
        (fun i hi j hj h ↦ hhit_inj i hi j hj h)
        (fun i _ j hj ↦ by have := hhit_lt j hj; omega)
    · exact wellFormedGateLayer_cnot_list (List.nodup_range.filter _)
        (fun k hk ↦ by have := List.mem_range.mp (List.mem_filter.mp hk).1; omega)
        (fun k hk ↦ by have := hhit_lt k (List.mem_range.mp (List.mem_filter.mp hk).1); omega)
        (fun i _ j _ h ↦ by omega)
        (fun i hi j hj h ↦ hhit_inj i (List.mem_range.mp (List.mem_filter.mp hi).1)
          j (List.mem_range.mp (List.mem_filter.mp hj).1) h)
        (fun i _ j hj ↦ by have := hhit_lt j (List.mem_range.mp (List.mem_filter.mp hj).1); omega)
    · exact hxor_wf l h
    · rw [wellFormedGateLayer_iff]
      refine ⟨fun g hg ↦ ?_, by simp [gateCodeWires_eq]; omega⟩
      rcases List.mem_singleton.mp hg with rfl
      refine ⟨by simp, by simp; omega, fun w hw ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> omega
    · rw [wellFormedGateLayer_iff]
      refine ⟨fun g hg ↦ ?_, by simp [gateCodeWires_eq]⟩
      rcases List.mem_singleton.mp hg with rfl
      exact ⟨by simp, by simp, fun w hw ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; omega⟩
    · exact (isClassical_fanOutTreeLayers (m := totalW) hcapM2 (by omega)
        (by rw [← hPm2]; omega) (Or.inl (by omega))).1 l h
    · refine wellFormedGateLayer_toffoli_range (fun b hb ↦ by omega)
        (fun b hb ↦ by
          split_ifs with hbm
          · have := hqs_lt b hbm; omega
          · omega)
        (fun b hb ↦ by omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun b₁ hb₁ b₂ hb₂ heq ↦ by
          by_cases h1 : b₁ < m + 1 <;> by_cases h2 : b₂ < m + 1 <;>
            simp only [h1, h2, ↓reduceIte] at heq
          · exact hqs_inj b₁ h1 b₂ h2 heq
          · exact absurd heq (hqs_ne_ph b₁ h1)
          · exact absurd heq.symm (hqs_ne_ph b₂ h2)
          · omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun _ _ b hb ↦ by
          split_ifs with hbm
          · have := hqs_lt b hbm; omega
          · omega)
        (fun _ _ _ _ ↦ by omega)
        (fun b hb _ _ ↦ by
          split_ifs with hbm
          · have := hqs_lt b hbm; omega
          · omega)
    · rw [wellFormedGateLayer_iff]
      refine ⟨fun g hg ↦ ?_, by simp [gateCodeWires_eq]; omega⟩
      rcases List.mem_singleton.mp hg with rfl
      refine ⟨by simp, by simp; omega, fun w hw ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> omega
  · intro l hl g hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with ((((((h | (rfl | rfl)) | h) | (rfl | rfl)) | h) | (rfl | rfl)) | h) | (rfl | rfl)
    · exact hfan_cl l h g hg
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
    · exact hand_cl l h g hg
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
    · exact hxor_cl l h g hg
    · rcases List.mem_singleton.mp hg with rfl; rfl
    · rcases List.mem_singleton.mp hg with rfl; rfl
    · exact (isClassical_fanOutTreeLayers (m := totalW) hcapM2 (by omega)
        (by rw [← hPm2]; omega) (Or.inl (by omega))).2 l h g hg
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
    · rcases List.mem_singleton.mp hg with rfl; rfl

/-- Helper: every query layer in `C.layers` has `slots.length ≤ C.maxParallelSlots`. -/
lemma mem_query_length_le_maxParallelSlots {C : LayeredOracleCircuit} {slots : List OracleSlot}
    (hmem : OracleLayer.query slots ∈ C.layers) :
    slots.length ≤ C.maxParallelSlots := by
  rw [LayeredOracleCircuit.maxParallelSlots_eq]
  have hgen : ∀ (ls : List OracleLayer) (acc : ℕ),
      OracleLayer.query slots ∈ ls →
      slots.length ≤
        ls.foldl (fun a L ↦ match L with | .gates _ => a | .query s => max a s.length) acc := by
    intro ls
    induction ls with
    | nil => intro _ h; simp at h
    | cons L rest ih =>
      intro acc h
      rw [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | hrest
      · have hle : ∀ (rs : List OracleLayer) (b : ℕ),
            b ≤ rs.foldl (fun a L ↦ match L with | .gates _ => a | .query s => max a s.length) b :=
          fun rs ↦ by
            induction rs with
            | nil => intro _; exact le_rfl
            | cons L' rs' ihr =>
              intro b; cases L' with
              | gates _ => exact ihr b
              | query s' => exact le_trans (le_max_left _ _) (ihr (max b s'.length))
        exact le_trans (le_max_right acc slots.length) (hle rest _)
      · exact ih _ hrest
  exact hgen C.layers 0 hmem

/-- `restrictCircuit C π` is well formed on `n`-bit inputs whenever `C` is. -/
theorem wellFormed_restrictCircuit {n : ℕ} {C : LayeredOracleCircuit}
    (hC : C.WellFormed n) (π : List (List Bool × Bool)) :
    (restrictCircuit C π).WellFormed n := by
  have hC' := (LayeredOracleCircuit.wellFormed_iff n C).mp hC
  unfold restrictCircuit
  dsimp only
  split_ifs with hemp
  · exact hC
  · rw [LayeredOracleCircuit.wellFormed_iff]
    dsimp only
    set πm := π.filter fun p ↦ decide (p.1.length ≤ C.queryWidth)
    have hK : 1 ≤ πm.length := by
      cases h : πm with
      | nil => simp [h] at hemp
      | cons _ _ => simp
    set stride := restrictSlotStride C.queryWidth πm.length
    set totalW := C.width + C.maxParallelSlots * stride
    refine ⟨by omega, by omega, fun L hL ↦ ?_⟩
    obtain ⟨L₀, hL₀, hLmem⟩ := List.mem_flatMap.mp hL
    have hL₀wf := hC'.2.2 L₀ hL₀
    cases L₀ with
    | gates gs =>
      rcases List.mem_singleton.mp hLmem with rfl
      rw [OracleLayer.wellFormed_gates_iff] at hL₀wf ⊢
      exact wellFormedGateLayer_mono (by omega) hL₀wf
    | query slots =>
      rw [OracleLayer.wellFormed_query_iff] at hL₀wf
      have hS : slots.length ≤ C.maxParallelSlots := mem_query_length_le_maxParallelSlots hL₀
      unfold restrictOracleLayer at hLmem
      dsimp only at hLmem
      set D := restrictSlotPreDepth C.queryWidth πm.length
      let blocks := (List.range slots.length).map fun j ↦
        slotRestrictPreLayers C.queryWidth πm (slots.getD j ([], 0)) (C.width + j * stride)
      have hslot_wf : ∀ j < slots.length,
          (slots.getD j ([], 0)).1.length = C.queryWidth + 1 ∧
          ((slots.getD j ([], 0)).2 :: (slots.getD j ([], 0)).1).Nodup ∧
          ∀ q ∈ (slots.getD j ([], 0)).2 :: (slots.getD j ([], 0)).1, q < C.width := by
        intro j hj
        rw [List.getD_eq_getElem _ _ hj]
        have hmem := List.getElem_mem hj
        exact ⟨hL₀wf.1 _ hmem, (List.nodup_flatMap.mp hL₀wf.2.1).1 _ hmem, hL₀wf.2.2 _ hmem⟩
      have hpre_wf : ∀ l ∈ transposeBlocks D blocks, WellFormedGateLayer totalW l := by
        refine wellFormed_transposeBlocks (fun B hB l hl ↦ ?_) ?_
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
          have hj' := List.mem_range.mp hj
          have hsw := hslot_wf j hj'
          have hmul : (j + 1) * stride ≤ C.maxParallelSlots * stride :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at hmul
          exact (isClassical_slotRestrictPreLayers hK hsw.1 hsw.2.1
            (fun q hq ↦ lt_of_lt_of_le (hsw.2.2 q hq) (by omega)) (by omega)).1 l hl
        · rw [List.pairwise_map]
          refine List.Pairwise.imp_of_mem (fun {j₁ j₂} hj₁ hj₂ hne ↦ ?_) List.nodup_range
          have hj₁' := List.mem_range.mp hj₁; have hj₂' := List.mem_range.mp hj₂
          have hsw₁ := hslot_wf j₁ hj₁'; have hsw₂ := hslot_wf j₂ hj₂'
          intro l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
          have h1 := mem_gateCodeWires_slotRestrictPreLayers hK hsw₁.1 hl₁ hg₁ hw₁
          have h2 := mem_gateCodeWires_slotRestrictPreLayers hK hsw₂.1 hl₂ hg₂ hw₂
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · have hpw := (List.nodup_flatMap.mp hL₀wf.2.1).2
            rw [List.getD_eq_getElem _ _ hj₁'] at h1
            rw [List.getD_eq_getElem _ _ hj₂'] at h2
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact List.pairwise_iff_getElem.mp hpw j₁ j₂ hj₁' hj₂' hlt h1 h2
            · exact List.pairwise_iff_getElem.mp hpw j₂ j₁ hj₂' hj₁' hgt h2 h1
          · have := hsw₁.2.2 w h1; omega
          · have := hsw₂.2.2 w h2; omega
          · rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (j₁ + 1) * stride ≤ j₂ * stride := Nat.mul_le_mul_right _ hlt
              rw [Nat.add_mul, one_mul] at this; omega
            · have : (j₂ + 1) * stride ≤ j₁ * stride := Nat.mul_le_mul_right _ hgt
              rw [Nat.add_mul, one_mul] at this; omega
      have hoff_le : restrictOffQsMask C.queryWidth πm.length + (C.queryWidth + 2) < stride := by
        simp only [stride, restrictSlotStride, restrictOffQsMask]; omega
      have hkick_lt : ∀ k ∈ (List.range slots.length).map
          (restrictKickWire C.width C.queryWidth πm.length), k < totalW := by
        intro k hk
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
        have hj' := List.mem_range.mp hj
        have hmul : (j + 1) * stride ≤ C.maxParallelSlots * stride :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at hmul
        change C.width + j * stride +
          (restrictOffQsMask C.queryWidth πm.length + (C.queryWidth + 2)) < totalW
        omega
      have hkick_nd : ((List.range slots.length).map
          (restrictKickWire C.width C.queryWidth πm.length)).Nodup := by
        refine List.nodup_range.map fun j₁ j₂ heq ↦ ?_
        change C.width + j₁ * stride + restrictOffKick C.queryWidth πm.length =
          C.width + j₂ * stride + restrictOffKick C.queryWidth πm.length at heq
        have hstr_pos : 0 < stride := by simp only [stride, restrictSlotStride]; omega
        exact Nat.eq_of_mul_eq_mul_right hstr_pos (by omega : j₁ * stride = j₂ * stride)
      simp only [List.mem_append, List.mem_map, List.mem_singleton, List.mem_reverse] at hLmem
      rcases hLmem with ((⟨gs, hgs, rfl⟩ | rfl) | ⟨gs, hgs, rfl⟩) | ⟨gs, ⟨l₀, hl₀, rfl⟩, rfl⟩
      · rw [OracleLayer.wellFormed_gates_iff]; exact hpre_wf gs hgs
      · rw [OracleLayer.wellFormed_query_iff]
        refine ⟨fun s hs ↦ ?_, ?_, fun s hs q hq ↦ ?_⟩
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs; simp [restrictMaskedSlot]
        · rw [List.flatMap_map, List.nodup_flatMap]
          refine ⟨fun j _ ↦ ?_, ?_⟩
          · simp only [restrictMaskedSlot, List.nodup_cons, List.mem_map, List.mem_range]
            refine ⟨by rintro ⟨b, hb, h⟩; omega, List.nodup_range.map fun _ _ h ↦ by omega⟩
          · refine List.Pairwise.imp_of_mem (fun {j₁ j₂} _ _ hne w hw₁ hw₂ ↦ ?_) List.nodup_range
            simp only [restrictMaskedSlot, List.mem_cons, List.mem_map, List.mem_range] at hw₁ hw₂
            have hbounds : ∀ j w,
                w = C.width + j * stride + restrictOffQsMask C.queryWidth πm.length +
                  (C.queryWidth + 1) ∨
                (∃ b < C.queryWidth + 1,
                  C.width + j * stride + restrictOffQsMask C.queryWidth πm.length + b = w) →
                C.width + j * stride + restrictOffQsMask C.queryWidth πm.length ≤ w ∧
                w < C.width + j * stride + stride := fun j w hw ↦ by
              rcases hw with rfl | ⟨b, hb, rfl⟩ <;> omega
            have hb₁ := hbounds j₁ w hw₁
            have hb₂ := hbounds j₂ w hw₂
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (j₁ + 1) * stride ≤ j₂ * stride := Nat.mul_le_mul_right _ hlt
              rw [Nat.add_mul, one_mul] at this; omega
            · have : (j₂ + 1) * stride ≤ j₁ * stride := Nat.mul_le_mul_right _ hgt
              rw [Nat.add_mul, one_mul] at this; omega
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
          have hj' := List.mem_range.mp hj
          have hmul : (j + 1) * stride ≤ C.maxParallelSlots * stride :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at hmul
          simp only [restrictMaskedSlot, List.mem_cons, List.mem_map, List.mem_range] at hq
          rcases hq with rfl | ⟨b, hb, rfl⟩
          · change C.width + j * stride + restrictOffQsMask C.queryWidth πm.length +
              (C.queryWidth + 1) < totalW
            omega
          · change C.width + j * stride + restrictOffQsMask C.queryWidth πm.length + b < totalW
            omega
      · rw [OracleLayer.wellFormed_gates_iff]
        exact wellFormed_parallelZLayers hkick_nd hkick_lt gs hgs
      · rw [OracleLayer.wellFormed_gates_iff]
        exact wellFormedGateLayer_reverse (hpre_wf l₀ hl₀)

/-! ### Part 5: Polynomial-Time Computability of `restrictCircuit` -/

lemma computableInPolyTime_transposeBlocks {α : Type} {enc : α ↪ List Bool}
    {D : α → ℕ} {blocks : α → List (List (List GateCode))}
    (hD : ComputableInPolyTime D enc encUnary)
    (hB : ComputableInPolyTime blocks enc (encList (encList (encList encGateCode)))) :
    ComputableInPolyTime (fun a ↦ transposeBlocks (D a) (blocks a))
      enc (encList (encList encGateCode)) := by
  let encP := encPair enc encUnary
  have hp1 : ComputableInPolyTime (fun p : α × ℕ ↦ p.1) encP enc := ComputableInPolyTime.id'.fst'
  have hr : ComputableInPolyTime (fun p : α × ℕ ↦ p.2) encP encUnary :=
    ComputableInPolyTime.id'.snd'
  have hrow : ComputableInPolyTime
      (fun p : α × ℕ ↦ (blocks p.1).flatMap fun B ↦ B.getD p.2 [])
      encP (encList encGateCode) :=
    ComputableInPolyTime.flatMapWithInput (hB.comp hp1)
      (ComputableInPolyTime.listGetDWithInput ComputableInPolyTime.id'.snd'
        (hr.comp ComputableInPolyTime.id'.fst') [])
  exact ComputableInPolyTime.mapWith hrow ComputableInPolyTime.id'
    (hD.trans ComputableInPolyTime.range)

end Papers.arxiv_2608_19158
