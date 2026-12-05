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

public import Papers.arxiv_2608_19158.UniversalSimRouting


import CslibFrontier.Computability.Circuit.Quantum.PhaseOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polylogarithmic-Depth Reversible Circuit Primitives

This module provides reusable, polynomial-time uniform, polylogarithmic-depth classical reversible
layered-circuit primitives under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `fanOutTreeLayers`: copies a single bit into `2^L` clean wires in `L + 1` layers.
* `xorTreeLayers`: computes the XOR of `2^L` wires into a clean tree bank in `≤ 2 * L + 1` layers.
* `andTreeLayers`: computes the AND of `2^L` wires into a clean tree bank in `max L 1` layers.
* `phaseKickbackLayers`: Bennett compute / `H X H` phase flip / uncompute in `2 * D + 3` layers.

## Main definitions

* `Papers.arxiv_2608_19158.fanOutTreeLayers`, `xorTreeLayers`, `andTreeLayers`,
  `phaseKickbackLayers`.

## Main results

* Exact `WellFormedGateLayer`, `IsClassical`, `classicalRun`, depth, and `ComputableInPolyTime`
  theorems for each primitive, plus `eval_phaseKickbackLayers`.
-/

public section

open Cslib Cslib.Quantum Cslib.BitString Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Helper Lemmas on Disjoint-Wire Layers and Classical Parallel Evaluation -/

/-- Every classical well-formed gate layer has `GateCode.IsClassical`. -/
lemma isClassical_of_wellFormed_classical {m : ℕ} {gs : List GateCode}
    (hwf : ∀ g ∈ gs, g.WellFormed m) (hcl : ∀ g ∈ gs, g.1 = false) :
    GateCode.IsClassical m gs :=
  fun g hg ↦ ⟨hcl g hg, hwf g hg⟩

/-- A `List (List GateCode)` of well-formed classical gate layers flattens to a classical list. -/
lemma isClassical_flatten_of_layers {m : ℕ} {ls : List (List GateCode)}
    (hwf : ∀ L ∈ ls, WellFormedGateLayer m L)
    (hcl : ∀ L ∈ ls, ∀ g ∈ L, g.1 = false) :
    GateCode.IsClassical m ls.flatten := by
  intro g hg
  rcases List.mem_flatten.mp hg with ⟨L, hL, hgL⟩
  exact ⟨hcl L hL g hgL, ((wellFormedGateLayer_iff m L).mp (hwf L hL)).1 g hgL⟩

/-- A list of single-target CNOTs `(false, dst j, [src j])` over `j ∈ List.range n` with injective
disjoint target and source ranges is a well-formed gate layer. -/
lemma wellFormedGateLayer_cnot_range {m n : ℕ} {dst src : ℕ → ℕ}
    (hdst_lt : ∀ j < n, dst j < m) (hsrc_lt : ∀ j < n, src j < m)
    (hdst_inj : ∀ i < n, ∀ j < n, dst i = dst j → i = j)
    (hsrc_inj : ∀ i < n, ∀ j < n, src i = src j → i = j)
    (hdisj : ∀ i < n, ∀ j < n, dst i ≠ src j) :
    WellFormedGateLayer m ((List.range n).map fun j ↦ ((false, dst j, [src j]) : GateCode)) := by
  rw [wellFormedGateLayer_iff]
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩
    have hjn := List.mem_range.mp hj
    refine ⟨by simp, ?_, ?_⟩
    · simp [hdisj j hjn j hjn]
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hdst_lt j hjn
      · exact hsrc_lt j hjn
  · rw [List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have hjn := List.mem_range.mp hj
      simp [gateCodeWires_eq, hdisj j hjn j hjn]
    · refine List.Pairwise.imp_of_mem (fun {i j} hi hj hij ↦ ?_) List.nodup_range
      have hin := List.mem_range.mp hi
      have hjn := List.mem_range.mp hj
      intro w hw1 hw2
      simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
      · exact hij (hdst_inj i hin j hjn h)
      · exact hdisj i hin j hjn h
      · exact hdisj j hjn i hin h.symm
      · exact hij (hsrc_inj i hin j hjn h)

/-- Classical action of a parallel layer of CNOTs `(false, dst j, [src j])` (`j < n`) where all
targets are distinct and disjoint from all sources. -/
lemma readBit_classicalRun_cnot_range {m n : ℕ} {dst src : ℕ → ℕ}
    (hdst_lt : ∀ j < n, dst j < m)
    (hdst_inj : ∀ i < n, ∀ j < n, dst i = dst j → i = j)
    (hdisj : ∀ i < n, ∀ j < n, dst i ≠ src j)
    (x : Fin m → Bool) (q : ℕ) :
    readBit (GateCode.classicalRun
      ((List.range n).map fun j ↦ ((false, dst j, [src j]) : GateCode)) x) q =
      match (List.range n).find? fun j ↦ dst j == q with
      | some j => readBit x q ^^ readBit x (src j)
      | none => readBit x q := by
  have hind : ∀ k ≤ n, ∀ q,
      readBit (GateCode.classicalRun
        ((List.range k).map fun j ↦ ((false, dst j, [src j]) : GateCode)) x) q =
        match (List.range k).find? fun j ↦ dst j == q with
        | some j => readBit x q ^^ readBit x (src j)
        | none => readBit x q := by
    intro k
    induction k with
    | zero => intro _ q; simp
    | succ k ih =>
      intro hk q
      rw [List.range_succ, List.map_append, List.map_singleton, GateCode.classicalRun_append,
        GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
        Bool.and_true]
      have hsrc_unmod : readBit (GateCode.classicalRun
          ((List.range k).map fun j ↦ ((false, dst j, [src j]) : GateCode)) x) (src k) =
          readBit x (src k) := by
        rw [ih (by omega) (src k)]
        have hnone : ((List.range k).find? fun j ↦ dst j == src k) = none := by
          rw [List.find?_eq_none]
          intro j hj
          have hjk := List.mem_range.mp hj
          simp [hdisj j (by omega) k (by omega)]
        rw [hnone]
      by_cases hq : q = dst k
      · subst hq
        have hlt : dst k < m := hdst_lt k (by omega)
        have hnone : ((List.range k).find? fun j ↦ dst j == dst k) = none := by
          rw [List.find?_eq_none]
          intro j hj
          have hjk := List.mem_range.mp hj
          simp only [beq_iff_eq]
          intro heq
          have := hdst_inj j (by omega) k (by omega) heq
          omega
        have hfind : ((List.range k ++ [k]).find? fun j ↦ dst j == dst k) = some k := by
          rw [List.find?_append, hnone]; simp
        rw [hfind, decide_eq_true (⟨rfl, hlt⟩ : dst k = dst k ∧ dst k < m), Bool.true_and,
          ih (by omega) (dst k), hnone, hsrc_unmod]
      · have hne : ¬(q = dst k ∧ dst k < m) := fun h ↦ hq h.1
        rw [decide_eq_false hne, Bool.false_and, Bool.xor_false, ih (by omega) q, List.find?_append]
        cases hf : (List.range k).find? fun j ↦ dst j == q with
        | some j => simp
        | none =>
          simp [show (dst k == q) = false from beq_eq_false_iff_ne.mpr (Ne.symm hq)]
  exact hind n le_rfl q

/-- A list of single-target NOTs `(false, dst j, [])` over `j ∈ js` with injective targets is a
well-formed gate layer. -/
lemma wellFormedGateLayer_not_list {m : ℕ} {js : List ℕ} {dst : ℕ → ℕ}
    (hnd : js.Nodup) (hdst_lt : ∀ j ∈ js, dst j < m)
    (hdst_inj : ∀ i ∈ js, ∀ j ∈ js, dst i = dst j → i = j) :
    WellFormedGateLayer m (js.map fun j ↦ ((false, dst j, []) : GateCode)) := by
  rw [wellFormedGateLayer_iff]
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩
    exact ⟨by simp, by simp, fun w hw ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact hdst_lt j hj⟩
  · rw [List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun j _ ↦ by simp [gateCodeWires_eq], ?_⟩
    refine List.Pairwise.imp_of_mem (fun {i j} hi hj hij ↦ ?_) hnd
    intro w hw1 hw2
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
    subst hw1
    exact hij (hdst_inj i hi j hj hw2)

/-- Classical action of a parallel layer of NOTs `(false, dst j, [])` (`j ∈ js`) with injective
targets. -/
lemma readBit_classicalRun_not_list {m : ℕ} {js : List ℕ} {dst : ℕ → ℕ}
    (hnd : js.Nodup) (hdst_lt : ∀ j ∈ js, dst j < m)
    (hdst_inj : ∀ i ∈ js, ∀ j ∈ js, dst i = dst j → i = j)
    (x : Fin m → Bool) (q : ℕ) :
    readBit (GateCode.classicalRun (js.map fun j ↦ ((false, dst j, []) : GateCode)) x) q =
      if ∃ j ∈ js, dst j = q then !readBit x q else readBit x q := by
  induction js generalizing x with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, GateCode.classicalRun_cons, ih hnd.2
      (fun j hj ↦ hdst_lt j (List.mem_cons_of_mem a hj))
      (fun i hi j hj ↦ hdst_inj i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj))]
    rw [GateCode.readBit_classicalStep]
    simp only [GateCode.target_mk, GateCode.controls_mk, List.all_nil]
    by_cases hqa : q = dst a
    · subst hqa
      have hlt : dst a < m := hdst_lt a (List.mem_cons_self ..)
      have hnot : ¬∃ j ∈ rest, dst j = dst a := by
        rintro ⟨j, hj, heq⟩
        exact hnd.1 (hdst_inj j (List.mem_cons_of_mem a hj) a (List.mem_cons_self ..) heq ▸ hj)
      simp [hlt, hnot]
    · have hne : ¬(q = dst a ∧ dst a < m) := fun h ↦ hqa h.1
      rw [decide_eq_false hne]
      simp [Ne.symm hqa]

/-- A list of single-target Toffolis `(false, dst j, [c1 j, c2 j])` over `j ∈ List.range n` with
all `dst j, c1 j, c2 j` pairwise distinct across `j` and `< m` is a well-formed gate layer. -/
lemma wellFormedGateLayer_toffoli_range {m n : ℕ} {dst c1 c2 : ℕ → ℕ}
    (hdst_lt : ∀ j < n, dst j < m) (hc1_lt : ∀ j < n, c1 j < m) (hc2_lt : ∀ j < n, c2 j < m)
    (hdst_inj : ∀ i < n, ∀ j < n, dst i = dst j → i = j)
    (hc1_inj : ∀ i < n, ∀ j < n, c1 i = c1 j → i = j)
    (hc2_inj : ∀ i < n, ∀ j < n, c2 i = c2 j → i = j)
    (hd1 : ∀ i < n, ∀ j < n, dst i ≠ c1 j)
    (hd2 : ∀ i < n, ∀ j < n, dst i ≠ c2 j)
    (h12 : ∀ i < n, ∀ j < n, c1 i ≠ c2 j) :
    WellFormedGateLayer m
      ((List.range n).map fun j ↦ ((false, dst j, [c1 j, c2 j]) : GateCode)) := by
  rw [wellFormedGateLayer_iff]
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩
    have hjn := List.mem_range.mp hj
    refine ⟨by simp, ?_, ?_⟩
    · simp [hd1 j hjn j hjn, hd2 j hjn j hjn, h12 j hjn j hjn]
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact hdst_lt j hjn
      · exact hc1_lt j hjn
      · exact hc2_lt j hjn
  · rw [List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have hjn := List.mem_range.mp hj
      simp [gateCodeWires_eq, hd1 j hjn j hjn, hd2 j hjn j hjn, h12 j hjn j hjn]
    · refine List.Pairwise.imp_of_mem (fun {i j} hi hj hij ↦ ?_) List.nodup_range
      have hin := List.mem_range.mp hi
      have hjn := List.mem_range.mp hj
      intro w hw1 hw2
      simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
      rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h | h
      · exact hij (hdst_inj i hin j hjn h)
      · exact hd1 i hin j hjn h
      · exact hd2 i hin j hjn h
      · exact hd1 j hjn i hin h.symm
      · exact hij (hc1_inj i hin j hjn h)
      · exact h12 i hin j hjn h
      · exact hd2 j hjn i hin h.symm
      · exact h12 j hjn i hin h.symm
      · exact hij (hc2_inj i hin j hjn h)

/-- Classical action of a parallel layer of Toffolis `(false, dst j, [c1 j, c2 j])` (`j < n`). -/
lemma readBit_classicalRun_toffoli_range {m n : ℕ} {dst c1 c2 : ℕ → ℕ}
    (hdst_lt : ∀ j < n, dst j < m)
    (hdst_inj : ∀ i < n, ∀ j < n, dst i = dst j → i = j)
    (hd1 : ∀ i < n, ∀ j < n, dst i ≠ c1 j)
    (hd2 : ∀ i < n, ∀ j < n, dst i ≠ c2 j)
    (x : Fin m → Bool) (q : ℕ) :
    readBit (GateCode.classicalRun
      ((List.range n).map fun j ↦ ((false, dst j, [c1 j, c2 j]) : GateCode)) x) q =
      match (List.range n).find? fun j ↦ dst j == q with
      | some j => readBit x q ^^ (readBit x (c1 j) && readBit x (c2 j))
      | none => readBit x q := by
  have hind : ∀ k ≤ n, ∀ q,
      readBit (GateCode.classicalRun
        ((List.range k).map fun j ↦ ((false, dst j, [c1 j, c2 j]) : GateCode)) x) q =
        match (List.range k).find? fun j ↦ dst j == q with
        | some j => readBit x q ^^ (readBit x (c1 j) && readBit x (c2 j))
        | none => readBit x q := by
    intro k
    induction k with
    | zero => intro _ q; simp
    | succ k ih =>
      intro hk q
      rw [List.range_succ, List.map_append, List.map_singleton, GateCode.classicalRun_append,
        GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
        Bool.and_true]
      have hc1_unmod : readBit (GateCode.classicalRun
          ((List.range k).map fun j ↦ ((false, dst j, [c1 j, c2 j]) : GateCode)) x) (c1 k) =
          readBit x (c1 k) := by
        rw [ih (by omega) (c1 k)]
        have hnone : ((List.range k).find? fun j ↦ dst j == c1 k) = none := by
          rw [List.find?_eq_none]
          intro j hj; simp [hd1 j (by have := List.mem_range.mp hj; omega) k (by omega)]
        rw [hnone]
      have hc2_unmod : readBit (GateCode.classicalRun
          ((List.range k).map fun j ↦ ((false, dst j, [c1 j, c2 j]) : GateCode)) x) (c2 k) =
          readBit x (c2 k) := by
        rw [ih (by omega) (c2 k)]
        have hnone : ((List.range k).find? fun j ↦ dst j == c2 k) = none := by
          rw [List.find?_eq_none]
          intro j hj; simp [hd2 j (by have := List.mem_range.mp hj; omega) k (by omega)]
        rw [hnone]
      by_cases hq : q = dst k
      · subst hq
        have hlt : dst k < m := hdst_lt k (by omega)
        have hnone : ((List.range k).find? fun j ↦ dst j == dst k) = none := by
          rw [List.find?_eq_none]
          intro j hj
          have hjk := List.mem_range.mp hj
          simp only [beq_iff_eq]
          intro heq
          have := hdst_inj j (by omega) k (by omega) heq
          omega
        have hfind : ((List.range k ++ [k]).find? fun j ↦ dst j == dst k) = some k := by
          rw [List.find?_append, hnone]; simp
        rw [hfind, decide_eq_true (⟨rfl, hlt⟩ : dst k = dst k ∧ dst k < m), Bool.true_and,
          ih (by omega) (dst k), hnone, hc1_unmod, hc2_unmod]
      · have hne : ¬(q = dst k ∧ dst k < m) := fun h ↦ hq h.1
        rw [decide_eq_false hne, Bool.false_and, Bool.xor_false, ih (by omega) q, List.find?_append]
        cases hf : (List.range k).find? fun j ↦ dst j == q with
        | some j => simp
        | none =>
          simp [show (dst k == q) = false from beq_eq_false_iff_ne.mpr (Ne.symm hq)]
  exact hind n le_rfl q

/-! ### Part 1: Polylog-Depth Binary Fan-Out Tree (`fanOutTreeLayers`) -/

/-- Copies bit `src` into all `2 ^ L` clean wires `dstBase .. dstBase + 2 ^ L - 1` in `L + 1`
parallel layers (assuming `2 ^ L ≤ cap`). -/
@[expose] def fanOutTreeLayers (cap src dstBase L : ℕ) : List (List GateCode) :=
  [(false, dstBase, [src])] ::
    (List.range L).map fun r ↦
      let step := cappedPow2 cap r
      (List.range step).map fun j ↦ (false, dstBase + step + j, [dstBase + j])

lemma fanOutTreeLayers_eq (cap src dstBase L : ℕ) :
    fanOutTreeLayers cap src dstBase L =
      [(false, dstBase, [src])] ::
        (List.range L).map fun r ↦
          let step := cappedPow2 cap r
          (List.range step).map fun j ↦ (false, dstBase + step + j, [dstBase + j]) := rfl

lemma length_fanOutTreeLayers (cap src dstBase L : ℕ) :
    (fanOutTreeLayers cap src dstBase L).length = L + 1 := by
  simp [fanOutTreeLayers]

lemma isClassical_fanOutTreeLayers {m cap src dstBase L : ℕ} (hcap : 2 ^ L ≤ cap)
    (hsrc_lt : src < m) (hdst_lt : dstBase + 2 ^ L ≤ m)
    (hsrc_disj : src < dstBase ∨ dstBase + 2 ^ L ≤ src) :
    (∀ layer ∈ fanOutTreeLayers cap src dstBase L, WellFormedGateLayer m layer) ∧
    (∀ layer ∈ fanOutTreeLayers cap src dstBase L, ∀ g ∈ layer, g.1 = false) := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
  constructor
  · intro layer hlayer
    simp only [fanOutTreeLayers, List.mem_cons, List.mem_map, List.mem_range] at hlayer
    rcases hlayer with rfl | ⟨r, hr, rfl⟩
    · rw [wellFormedGateLayer_iff]
      refine ⟨fun g hg ↦ ?_, ?_⟩
      · rcases List.mem_singleton.mp hg with rfl
        refine ⟨by simp, by simp; omega, fun w hw ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> omega
      · simp [gateCodeWires_eq]; omega
    · have h2r : 2 ^ r ≤ cap := le_trans (Nat.pow_le_pow_right (by norm_num) hr.le) hcap
      have hstep : cappedPow2 cap r = 2 ^ r := by rw [cappedPow2_eq, min_eq_right h2r]
      have h2r1 : 2 ^ r + 2 ^ r ≤ 2 ^ L := by
        have : 2 ^ (r + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hr
        rw [pow_succ] at this; omega
      simp only [hstep]
      exact wellFormedGateLayer_cnot_range (fun j hj ↦ by omega) (fun j hj ↦ by omega)
        (fun i _ j _ h ↦ by omega) (fun i _ j _ h ↦ by omega) (fun i _ j hj ↦ by omega)
  · intro layer hlayer g hg
    simp only [fanOutTreeLayers, List.mem_cons, List.mem_map, List.mem_range] at hlayer
    rcases hlayer with rfl | ⟨r, _, rfl⟩
    · rcases List.mem_singleton.mp hg with rfl; rfl
    · rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl

lemma readBit_classicalRun_fanOutTreeLayers {m cap src dstBase L : ℕ} (hcap : 2 ^ L ≤ cap)
    (hdst_lt : dstBase + 2 ^ L ≤ m)
    (hsrc_disj : src < dstBase ∨ dstBase + 2 ^ L ≤ src)
    {x : Fin m → Bool} (hclean : ∀ j < 2 ^ L, readBit x (dstBase + j) = false) (q : ℕ) :
    readBit (GateCode.classicalRun (fanOutTreeLayers cap src dstBase L).flatten x) q =
      if dstBase ≤ q ∧ q < dstBase + 2 ^ L then readBit x src else readBit x q := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
  have hstep0 : ∀ q,
      readBit (GateCode.classicalRun [(false, dstBase, [src])] x) q =
        if dstBase ≤ q ∧ q < dstBase + 2 ^ 0 then readBit x src else readBit x q := by
    intro q
    rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
    simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true,
      pow_zero]
    by_cases hq : q = dstBase
    · subst hq
      have h0 := hclean 0 h1
      simp only [add_zero] at h0
      rw [decide_eq_true (⟨rfl, by omega⟩ : q = q ∧ q < m), ite_eq_left (by omega), h0]
      simp
    · have h1' : ¬(q = dstBase ∧ dstBase < m) := fun h ↦ hq h.1
      have h2' : ¬(dstBase ≤ q ∧ q < dstBase + 1) := by omega
      rw [decide_eq_false h1', ite_eq_right h2']
      simp
  have hind : ∀ r ≤ L, ∀ q,
      readBit (GateCode.classicalRun
        (([(false, dstBase, [src])] ::
          ((List.range r).map fun k ↦
            let step := cappedPow2 cap k
            (List.range step).map fun j ↦
              (false, dstBase + step + j, [dstBase + j]))).flatten) x) q =
        if dstBase ≤ q ∧ q < dstBase + 2 ^ r then readBit x src else readBit x q := by
    intro r
    induction r with
    | zero => intro _ q; simpa using hstep0 q
    | succ r ih =>
      intro hr q
      rw [List.range_succ, List.map_append, List.map_singleton, ← List.cons_append,
        List.flatten_append, List.flatten_singleton, GateCode.classicalRun_append]
      have h2r : 2 ^ r ≤ cap := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hcap
      have hstep : cappedPow2 cap r = 2 ^ r := by rw [cappedPow2_eq, min_eq_right h2r]
      have h2r1 : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ]; omega
      have hleL : 2 ^ (r + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hr
      simp only [hstep]
      set y := GateCode.classicalRun
        (([(false, dstBase, [src])] ::
          ((List.range r).map fun k ↦
            let step := cappedPow2 cap k
            (List.range step).map fun j ↦ (false, dstBase + step + j, [dstBase + j]))).flatten) x
      rw [readBit_classicalRun_cnot_range (fun j hj ↦ by omega) (fun i _ j _ h ↦ by omega)
        (fun i _ j hj ↦ by omega)]
      by_cases hmid : dstBase + 2 ^ r ≤ q ∧ q < dstBase + 2 ^ (r + 1)
      · have hfind : ((List.range (2 ^ r)).find? fun j ↦ dstBase + 2 ^ r + j == q) =
            some (q - (dstBase + 2 ^ r)) := by
          rw [List.find?_eq_some_iff_append]
          refine ⟨by simp; omega, List.range (q - (dstBase + 2 ^ r)),
            (List.range (2 ^ r - 1 - (q - (dstBase + 2 ^ r)))).map
              (· + (q - (dstBase + 2 ^ r) + 1)), ?_, ?_⟩
          · have hsp : 2 ^ r = (q - (dstBase + 2 ^ r)) +
                (1 + (2 ^ r - 1 - (q - (dstBase + 2 ^ r)))) := by omega
            conv_lhs => rw [hsp, List.range_add, List.range_add]
            simp [List.map_map, Function.comp_def, add_assoc, add_comm]
          · intro j hj; have := List.mem_range.mp hj; simp; omega
        rw [hfind]
        dsimp only
        have hyq : readBit y q = false := by
          rw [ih (by omega) q, ite_eq_right (by omega)]
          have hqeq : q = dstBase + (q - dstBase) := by omega
          rw [hqeq]
          exact hclean (q - dstBase) (by omega)
        have hys : readBit y (dstBase + (q - (dstBase + 2 ^ r))) = readBit x src := by
          rw [ih (by omega), ite_eq_left (by omega)]
        rw [hyq, hys, Bool.false_xor, ite_eq_left (by omega)]
      · have hnone : ((List.range (2 ^ r)).find? fun j ↦ dstBase + 2 ^ r + j == q) = none := by
          rw [List.find?_eq_none]
          intro j hj; have := List.mem_range.mp hj; simp; omega
        rw [hnone]
        dsimp only
        rw [ih (by omega) q]
        by_cases hlo : dstBase ≤ q ∧ q < dstBase + 2 ^ r
        · rw [ite_eq_left hlo, ite_eq_left (by omega)]
        · rw [ite_eq_right hlo, ite_eq_right (by omega)]
  simpa [fanOutTreeLayers] using hind L le_rfl q

/-- Polynomial-time computability of `fanOutTreeLayers`. -/
lemma computableInPolyTime_fanOutTreeLayers {α : Type} {enc : α ↪ List Bool}
    {cap src dstBase L : α → ℕ}
    (hcap : ComputableInPolyTime cap enc encUnary)
    (hsrc : ComputableInPolyTime src enc encUnary)
    (hdst : ComputableInPolyTime dstBase enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) :
    ComputableInPolyTime (fun a ↦ fanOutTreeLayers (cap a) (src a) (dstBase a) (L a))
      enc (encList (encList encGateCode)) := by
  have h0 : ComputableInPolyTime (fun a ↦ [((false, dstBase a, [src a]) : GateCode)])
      enc (encList encGateCode) := by fun_prop
  have hstep : ComputableInPolyTime
      (fun p : α × ℕ ↦
        (List.range (cappedPow2 (cap p.1) p.2)).map fun j ↦
          ((false, dstBase p.1 + cappedPow2 (cap p.1) p.2 + j, [dstBase p.1 + j]) : GateCode))
      (encPair enc encUnary) (encList encGateCode) := by
    let encP := encPair enc encUnary
    have hp1 : ComputableInPolyTime (fun p : α × ℕ ↦ p.1) encP enc := ComputableInPolyTime.id'.fst'
    have hr : ComputableInPolyTime (fun p : α × ℕ ↦ p.2) encP encUnary :=
      ComputableInPolyTime.id'.snd'
    have hst : ComputableInPolyTime (fun p : α × ℕ ↦ cappedPow2 (cap p.1) p.2) encP encUnary :=
      computableInPolyTime_cappedPow2.comp ((hcap.comp hp1).prod hr)
    have hgate : ComputableInPolyTime
        (fun q : (α × ℕ) × ℕ ↦
          ((false, dstBase q.1.1 + cappedPow2 (cap q.1.1) q.1.2 + q.2,
            [dstBase q.1.1 + q.2]) : GateCode))
        (encPair encP encUnary) encGateCode := by
      have hq1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ q.1) (encPair encP encUnary) encP :=
        ComputableInPolyTime.id'.fst'
      have hj : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ q.2) (encPair encP encUnary) encUnary :=
        ComputableInPolyTime.id'.snd'
      have hdst' := hdst.comp (hp1.comp hq1)
      have hst' := hst.comp hq1
      fun_prop
    exact ComputableInPolyTime.mapWith hgate ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hst)
  exact ComputableInPolyTime.cons' h0
    (ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hL))

/-! ### Part 2: Polylog-Depth Binary XOR Tree (`xorTreeLayers`) and AND Tree (`andTreeLayers`) -/

/-- Level-`r` node wire index for a `2 ^ L`-leaf binary reduction tree (`r = 0` reads `inBase`). -/
@[expose] def binTreeWire (inBase ancBase stride r j : ℕ) : ℕ :=
  if r = 0 then inBase + j else ancBase + (r - 1) * stride + j

lemma binTreeWire_eq (inBase ancBase stride r j : ℕ) :
    binTreeWire inBase ancBase stride r j =
      if r = 0 then inBase + j else ancBase + (r - 1) * stride + j := rfl

/-- Output wire index of `xorTreeLayers` and `andTreeLayers`
(inside `[ancBase, ancBase + max L 1 * 2^L)`). -/
@[expose] def binTreeOutWire (ancBase stride L : ℕ) : ℕ :=
  if L = 0 then ancBase else ancBase + (L - 1) * stride

lemma binTreeOutWire_eq (ancBase stride L : ℕ) :
    binTreeOutWire ancBase stride L =
      if L = 0 then ancBase else ancBase + (L - 1) * stride := rfl

/-- Computes the XOR of `2 ^ L` wires starting at `inBase` into
`binTreeOutWire ancBase (cappedPow2 cap L) L` using clean ancillas
`[ancBase, ancBase + max L 1 * 2^L)`, in `≤ 2 * L + 1` layers. -/
@[expose] def xorTreeLayers (cap inBase ancBase L : ℕ) : List (List GateCode) :=
  if L = 0 then [[(false, ancBase, [inBase])]]
  else
    let stride := cappedPow2 cap L
    (List.range L).flatMap fun r ↦
      let pairs := cappedPow2 cap (L - 1 - r)
      [ (List.range pairs).map fun j ↦
          (false, ancBase + r * stride + j, [binTreeWire inBase ancBase stride r (2 * j)]),
        (List.range pairs).map fun j ↦
          (false, ancBase + r * stride + j, [binTreeWire inBase ancBase stride r (2 * j + 1)]) ]

lemma xorTreeLayers_eq (cap inBase ancBase L : ℕ) :
    xorTreeLayers cap inBase ancBase L =
      if L = 0 then [[(false, ancBase, [inBase])]]
      else
        let stride := cappedPow2 cap L
        (List.range L).flatMap fun r ↦
          let pairs := cappedPow2 cap (L - 1 - r)
          [ (List.range pairs).map fun j ↦
              (false, ancBase + r * stride + j, [binTreeWire inBase ancBase stride r (2 * j)]),
            (List.range pairs).map fun j ↦
              (false, ancBase + r * stride + j,
                [binTreeWire inBase ancBase stride r (2 * j + 1)]) ] := rfl

lemma length_xorTreeLayers_le (cap inBase ancBase L : ℕ) :
    (xorTreeLayers cap inBase ancBase L).length ≤ 2 * L + 1 := by
  unfold xorTreeLayers
  split_ifs with h0
  · simp
  · simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, List.length_range, smul_eq_mul]
    omega

lemma isClassical_xorTreeLayers {m cap inBase ancBase L : ℕ} (hcap : 2 ^ L ≤ cap)
    (hin_lt : inBase + 2 ^ L ≤ m) (hanc_lt : ancBase + max L 1 * 2 ^ L ≤ m)
    (hdisj : inBase + 2 ^ L ≤ ancBase ∨ ancBase + max L 1 * 2 ^ L ≤ inBase) :
    (∀ layer ∈ xorTreeLayers cap inBase ancBase L, WellFormedGateLayer m layer) ∧
    (∀ layer ∈ xorTreeLayers cap inBase ancBase L, ∀ g ∈ layer, g.1 = false) := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
  unfold xorTreeLayers
  split_ifs with h0
  · subst h0
    simp only [pow_zero, Nat.max_eq_right (Nat.zero_le 1), one_mul] at hin_lt hanc_lt hdisj ⊢
    constructor
    · intro layer hl
      rcases List.mem_singleton.mp hl with rfl
      rw [wellFormedGateLayer_iff]
      refine ⟨fun g hg ↦ ?_, ?_⟩
      · rcases List.mem_singleton.mp hg with rfl
        refine ⟨by simp, by simp; omega, fun w hw ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> omega
      · simp [gateCodeWires_eq]; omega
    · intro layer hl g hg
      rcases List.mem_singleton.mp hl with rfl
      rcases List.mem_singleton.mp hg with rfl; rfl
  · have hL1 : 1 ≤ L := by omega
    have hmax : max L 1 = L := Nat.max_eq_left hL1
    rw [hmax] at hanc_lt hdisj
    have hstr : cappedPow2 cap L = 2 ^ L := by rw [cappedPow2_eq, min_eq_right hcap]
    constructor
    · intro layer hl
      simp only [hstr, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hl
      rcases hl with ⟨r, hr, rfl | rfl⟩
      all_goals
        have hp_le : 2 ^ (L - 1 - r) ≤ cap :=
          le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hcap
        have hp : cappedPow2 cap (L - 1 - r) = 2 ^ (L - 1 - r) := by
          rw [cappedPow2_eq, min_eq_right hp_le]
        have h2p : 2 * 2 ^ (L - 1 - r) ≤ 2 ^ L := by
          calc 2 * 2 ^ (L - 1 - r) = 2 ^ (L - 1 - r + 1) := by rw [pow_succ, mul_comm]
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hrL : (r + 1) * 2 ^ L ≤ L * 2 ^ L := Nat.mul_le_mul_right _ hr
        simp only [hp]
        refine wellFormedGateLayer_cnot_range (fun j hj ↦ by nlinarith) ?_
          (fun i _ j _ h ↦ by omega) ?_ ?_
        · intro j hj
          unfold binTreeWire
          split_ifs with hr0
          · omega
          · have : r * 2 ^ L ≤ L * 2 ^ L := Nat.mul_le_mul_right _ hr.le
            have : (r - 1) * 2 ^ L + 2 ^ L = r * 2 ^ L := by
              conv_rhs => rw [show r = (r - 1) + 1 by omega, Nat.add_mul, one_mul]
            nlinarith
        · intro i hi j hj h
          unfold binTreeWire at h
          split_ifs at h <;> omega
        · intro i hi j hj
          unfold binTreeWire
          split_ifs with hr0
          · rcases hdisj with hd | hd <;> nlinarith
          · have : (r - 1) * 2 ^ L + 2 ^ L = r * 2 ^ L := by
              conv_rhs => rw [show r = (r - 1) + 1 by omega, Nat.add_mul, one_mul]
            nlinarith
    · intro layer hl g hg
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with ⟨r, _, rfl | rfl⟩ <;> (rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl)

private lemma foldl_xor_append (xs ys : List Bool) (init : Bool) :
    (xs ++ ys).foldl xor init = ((xs.foldl xor init) ^^ (ys.foldl xor false)) := by
  have hgen : ∀ (zs : List Bool) (a : Bool), zs.foldl xor a = (a ^^ zs.foldl xor false) := by
    intro zs
    induction zs with
    | nil => intro a; simp
    | cons z zs ih =>
      intro a
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (a ^^ z), ih z, Bool.xor_assoc]
  rw [List.foldl_append, hgen ys]

lemma readBit_classicalRun_xorTreeLayers {m cap inBase ancBase L : ℕ} (hcap : 2 ^ L ≤ cap)
    (hanc_lt : ancBase + max L 1 * 2 ^ L ≤ m)
    (hdisj : inBase + 2 ^ L ≤ ancBase ∨ ancBase + max L 1 * 2 ^ L ≤ inBase)
    {x : Fin m → Bool}
    (hclean : ∀ q, ancBase ≤ q → q < ancBase + max L 1 * 2 ^ L → readBit x q = false) :
    readBit (GateCode.classicalRun (xorTreeLayers cap inBase ancBase L).flatten x)
      (binTreeOutWire ancBase (cappedPow2 cap L) L) =
      ((List.range (2 ^ L)).map fun j ↦ readBit x (inBase + j)).foldl xor false ∧
    ∀ q, (q < ancBase ∨ ancBase + max L 1 * 2 ^ L ≤ q) →
      readBit (GateCode.classicalRun (xorTreeLayers cap inBase ancBase L).flatten x) q =
        readBit x q := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
  have hstr : cappedPow2 cap L = 2 ^ L := by rw [cappedPow2_eq, min_eq_right hcap]
  unfold xorTreeLayers binTreeOutWire
  split_ifs with h0
  · subst h0
    simp only [pow_zero, Nat.max_eq_right (Nat.zero_le 1), one_mul] at hanc_lt hdisj hclean ⊢
    constructor
    · rw [List.flatten_singleton, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
        GateCode.readBit_classicalStep]
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
        Bool.and_true, show ancBase < m by omega, and_self, decide_true, Bool.true_and,
        hclean ancBase le_rfl (by omega), Bool.false_xor]
      simp [List.range_one]
    · intro q hq
      rw [List.flatten_singleton, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
        GateCode.readBit_classicalStep]
      simp only [GateCode.target_mk, GateCode.controls_mk]
      rw [decide_eq_false (by omega), Bool.false_and, Bool.xor_false]
  · have hL1 : 1 ≤ L := by omega
    have hmax : max L 1 = L := Nat.max_eq_left hL1
    rw [hmax] at hanc_lt hdisj hclean ⊢
    simp only [hstr]
    let stepLayers (r : ℕ) : List (List GateCode) :=
      let pairs := cappedPow2 cap (L - 1 - r)
      [ (List.range pairs).map fun j ↦
          (false, ancBase + r * 2 ^ L + j, [binTreeWire inBase ancBase (2 ^ L) r (2 * j)]),
        (List.range pairs).map fun j ↦
          (false, ancBase + r * 2 ^ L + j, [binTreeWire inBase ancBase (2 ^ L) r (2 * j + 1)]) ]
    have hind : ∀ t ≤ L,
        let y := GateCode.classicalRun (((List.range t).flatMap stepLayers).flatten) x
        (∀ r < t, ∀ j < 2 ^ (L - 1 - r),
          readBit y (ancBase + r * 2 ^ L + j) =
            ((List.range (2 ^ (r + 1))).map fun d ↦
              readBit x (inBase + (j * 2 ^ (r + 1) + d))).foldl xor false) ∧
        (∀ q, (q < ancBase ∨ ancBase + t * 2 ^ L ≤ q) → readBit y q = readBit x q) := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨fun r hr ↦ by omega, fun q _ ↦ rfl⟩
      | succ t ih =>
        intro ht
        have ⟨ih_val, ih_out⟩ := ih (by omega)
        set y₀ := GateCode.classicalRun (((List.range t).flatMap stepLayers).flatten) x
        have hp_le : 2 ^ (L - 1 - t) ≤ cap :=
          le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hcap
        have hp : cappedPow2 cap (L - 1 - t) = 2 ^ (L - 1 - t) := by
          rw [cappedPow2_eq, min_eq_right hp_le]
        have h2p : 2 * 2 ^ (L - 1 - t) ≤ 2 ^ L := by
          calc 2 * 2 ^ (L - 1 - t) = 2 ^ (L - 1 - t + 1) := by rw [pow_succ, mul_comm]
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
        have htL : (t + 1) * 2 ^ L ≤ L * 2 ^ L := Nat.mul_le_mul_right _ ht
        have hflat : (((List.range (t + 1)).flatMap stepLayers).flatten) =
            (((List.range t).flatMap stepLayers).flatten) ++
              ((List.range (2 ^ (L - 1 - t))).map fun j ↦
                ((false, ancBase + t * 2 ^ L + j,
                  [binTreeWire inBase ancBase (2 ^ L) t (2 * j)]) : GateCode)) ++
              ((List.range (2 ^ (L - 1 - t))).map fun j ↦
                ((false, ancBase + t * 2 ^ L + j,
                  [binTreeWire inBase ancBase (2 ^ L) t (2 * j + 1)]) : GateCode)) := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatten_append]
          simp [stepLayers, hp, List.append_assoc]
        have hsrc_disj : ∀ (b : ℕ), b ≤ 1 → ∀ i < 2 ^ (L - 1 - t), ∀ j < 2 ^ (L - 1 - t),
            ancBase + t * 2 ^ L + i ≠ binTreeWire inBase ancBase (2 ^ L) t (2 * j + b) := by
          intro b hb i hi j hj
          unfold binTreeWire
          split_ifs with ht0
          · rcases hdisj with hd | hd <;> nlinarith
          · have : (t - 1) * 2 ^ L + 2 ^ L = t * 2 ^ L := by
              conv_rhs => rw [show t = (t - 1) + 1 by omega, Nat.add_mul, one_mul]
            nlinarith
        have hrun_q : ∀ q,
            readBit
                (GateCode.classicalRun (((List.range (t + 1)).flatMap stepLayers).flatten) x) q =
              if ancBase + t * 2 ^ L ≤ q ∧ q < ancBase + t * 2 ^ L + 2 ^ (L - 1 - t) then
                let j := q - (ancBase + t * 2 ^ L)
                (readBit y₀ q ^^ readBit y₀ (binTreeWire inBase ancBase (2 ^ L) t (2 * j))) ^^
                  readBit y₀ (binTreeWire inBase ancBase (2 ^ L) t (2 * j + 1))
              else readBit y₀ q := by
          intro q
          rw [hflat, GateCode.classicalRun_append, GateCode.classicalRun_append]
          set y₁ := GateCode.classicalRun
            ((List.range (2 ^ (L - 1 - t))).map fun j ↦
              ((false, ancBase + t * 2 ^ L + j,
                [binTreeWire inBase ancBase (2 ^ L) t (2 * j)]) : GateCode)) y₀
          have hy₁ : ∀ u, readBit y₁ u =
              match (List.range (2 ^ (L - 1 - t))).find? fun j ↦ ancBase + t * 2 ^ L + j == u with
              | some j => readBit y₀ u ^^ readBit y₀ (binTreeWire inBase ancBase (2 ^ L) t (2 * j))
              | none => readBit y₀ u := fun u ↦
            readBit_classicalRun_cnot_range (fun j hj ↦ by nlinarith)
              (fun i _ j _ h ↦ by omega)
              (fun i hi j hj ↦ by simpa using hsrc_disj 0 (by omega) i hi j hj) y₀ u
          rw [readBit_classicalRun_cnot_range (fun j hj ↦ by nlinarith)
            (fun i _ j _ h ↦ by omega) (hsrc_disj 1 le_rfl)]
          by_cases hq : ancBase + t * 2 ^ L ≤ q ∧ q < ancBase + t * 2 ^ L + 2 ^ (L - 1 - t)
          · set j := q - (ancBase + t * 2 ^ L)
            have hjlt : j < 2 ^ (L - 1 - t) := by omega
            have hfind : ((List.range (2 ^ (L - 1 - t))).find? fun k ↦
                ancBase + t * 2 ^ L + k == q) = some j := by
              rw [List.find?_eq_some_iff_append]
              refine ⟨by simp [j]; omega, List.range j,
                (List.range (2 ^ (L - 1 - t) - 1 - j)).map (· + (j + 1)), ?_, ?_⟩
              · have hsp : 2 ^ (L - 1 - t) = j + (1 + (2 ^ (L - 1 - t) - 1 - j)) := by omega
                conv_lhs => rw [hsp, List.range_add, List.range_add]
                simp [List.map_map, Function.comp_def, add_assoc, add_comm]
              · intro k hk; have := List.mem_range.mp hk; simp; omega
            have hnone_s : ((List.range (2 ^ (L - 1 - t))).find? fun k ↦
                ancBase + t * 2 ^ L + k == binTreeWire inBase ancBase (2 ^ L) t (2 * j + 1)) =
                none := by
              rw [List.find?_eq_none]
              intro k hk
              have := List.mem_range.mp hk
              simp [hsrc_disj 1 le_rfl k this j hjlt]
            rw [hfind, ite_eq_left hq]
            dsimp only
            rw [hy₁ q, hfind, hy₁, hnone_s]
          · have hnone : ((List.range (2 ^ (L - 1 - t))).find? fun k ↦
                ancBase + t * 2 ^ L + k == q) = none := by
              rw [List.find?_eq_none]
              intro k hk; have := List.mem_range.mp hk; simp; omega
            rw [hnone, ite_eq_right hq]
            dsimp only
            rw [hy₁ q, hnone]
        constructor
        · intro r hr j hj
          rw [hrun_q]
          by_cases hrt : r = t
          · subst hrt
            rw [ite_eq_left (by omega)]
            have hsub : ancBase + r * 2 ^ L + j - (ancBase + r * 2 ^ L) = j := by omega
            simp only [hsub]
            have hq0 : readBit y₀ (ancBase + r * 2 ^ L + j) = false := by
              rw [ih_out _ (Or.inr (by omega))]
              exact hclean _ (by omega) (by nlinarith)
            rw [hq0, Bool.false_xor]
            have hchild : ∀ b < 2,
                readBit y₀ (binTreeWire inBase ancBase (2 ^ L) r (2 * j + b)) =
                  ((List.range (2 ^ r)).map fun d ↦
                    readBit x (inBase + ((2 * j + b) * 2 ^ r + d))).foldl xor false := by
              intro b hb
              unfold binTreeWire
              split_ifs with hr0
              · subst hr0
                rw [ih_out _ (by rcases hdisj with hd | hd <;> [left; right] <;> omega)]
                simp [List.range_one]
              · have h1' := ih_val (r - 1) (by omega) (2 * j + b) (by
                  have hpow : 2 * 2 ^ (L - 1 - r) = 2 ^ (L - 1 - (r - 1)) := by
                    rw [show L - 1 - (r - 1) = (L - 1 - r) + 1 by omega, pow_succ, mul_comm]
                  omega)
                rwa [show r - 1 + 1 = r by omega] at h1'
            rw [show 2 * j = 2 * j + 0 by omega, hchild 0 (by omega), hchild 1 (by omega)]
            have hsplit : List.range (2 ^ (r + 1)) =
                List.range (2 ^ r) ++ (List.range (2 ^ r)).map (2 ^ r + ·) := by
              rw [pow_succ, mul_two, List.range_add]
            rw [hsplit, List.map_append, foldl_xor_append, List.map_map]
            congr 1
            · congr 1
              refine List.map_congr_left fun d _ ↦ ?_
              congr 1; ring_nf
            · congr 1
              refine List.map_congr_left fun d _ ↦ ?_
              simp only [Function.comp_def]
              congr 1; ring_nf
          · have hlt : r < t := by omega
            have hnot : ¬(ancBase + t * 2 ^ L ≤ ancBase + r * 2 ^ L + j ∧
                ancBase + r * 2 ^ L + j < ancBase + t * 2 ^ L + 2 ^ (L - 1 - t)) := by
              rintro ⟨hle, _⟩
              have h1' : (r + 1) * 2 ^ L ≤ t * 2 ^ L := Nat.mul_le_mul_right _ hlt
              have h2' : j < 2 ^ L := lt_of_lt_of_le hj
                (Nat.pow_le_pow_right (by norm_num) (by omega))
              nlinarith
            rw [ite_eq_right hnot]
            exact ih_val r hlt j hj
        · intro q hq
          rw [hrun_q]
          have hnot : ¬(ancBase + t * 2 ^ L ≤ q ∧ q < ancBase + t * 2 ^ L + 2 ^ (L - 1 - t)) := by
            rcases hq with hq | hq
            · omega
            · have : (t + 1) * 2 ^ L = t * 2 ^ L + 2 ^ L := by rw [Nat.add_mul, one_mul]
              omega
          rw [ite_eq_right hnot]
          exact ih_out q (by
            rcases hq with hq | hq
            · exact Or.inl hq
            · exact Or.inr (by
                have : t * 2 ^ L ≤ (t + 1) * 2 ^ L := Nat.mul_le_mul_right _ (Nat.le_succ t)
                omega))
    have ⟨hval, hout⟩ := hind L le_rfl
    refine ⟨?_, hout⟩
    have h0' := hval (L - 1) (by omega) 0 (by simp)
    simpa [show L - 1 + 1 = L by omega] using h0'

/-- Computes the AND of `2 ^ L` wires starting at `inBase` into
`binTreeOutWire ancBase (cappedPow2 cap L) L` using clean ancillas
`[ancBase, ancBase + max L 1 * 2^L)`, in `max L 1` layers. -/
@[expose] def andTreeLayers (cap inBase ancBase L : ℕ) : List (List GateCode) :=
  if L = 0 then [[(false, ancBase, [inBase])]]
  else
    let stride := cappedPow2 cap L
    (List.range L).map fun r ↦
      let pairs := cappedPow2 cap (L - 1 - r)
      (List.range pairs).map fun j ↦
        (false, ancBase + r * stride + j,
          [binTreeWire inBase ancBase stride r (2 * j),
           binTreeWire inBase ancBase stride r (2 * j + 1)])

lemma andTreeLayers_eq (cap inBase ancBase L : ℕ) :
    andTreeLayers cap inBase ancBase L =
      if L = 0 then [[(false, ancBase, [inBase])]]
      else
        let stride := cappedPow2 cap L
        (List.range L).map fun r ↦
          let pairs := cappedPow2 cap (L - 1 - r)
          (List.range pairs).map fun j ↦
            (false, ancBase + r * stride + j,
              [binTreeWire inBase ancBase stride r (2 * j),
               binTreeWire inBase ancBase stride r (2 * j + 1)]) := rfl

lemma length_andTreeLayers_le (cap inBase ancBase L : ℕ) :
    (andTreeLayers cap inBase ancBase L).length ≤ L + 1 := by
  unfold andTreeLayers; split_ifs <;> simp

lemma isClassical_andTreeLayers {m cap inBase ancBase L : ℕ} (hcap : 2 ^ L ≤ cap)
    (hin_lt : inBase + 2 ^ L ≤ m) (hanc_lt : ancBase + max L 1 * 2 ^ L ≤ m)
    (hdisj : inBase + 2 ^ L ≤ ancBase ∨ ancBase + max L 1 * 2 ^ L ≤ inBase) :
    (∀ layer ∈ andTreeLayers cap inBase ancBase L, WellFormedGateLayer m layer) ∧
    (∀ layer ∈ andTreeLayers cap inBase ancBase L, ∀ g ∈ layer, g.1 = false) := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
  unfold andTreeLayers
  split_ifs with h0
  · subst h0
    simp only [pow_zero, Nat.max_eq_right (Nat.zero_le 1), one_mul] at hin_lt hanc_lt hdisj ⊢
    constructor
    · intro layer hl
      rcases List.mem_singleton.mp hl with rfl
      rw [wellFormedGateLayer_iff]
      refine ⟨fun g hg ↦ ?_, ?_⟩
      · rcases List.mem_singleton.mp hg with rfl
        refine ⟨by simp, by simp; omega, fun w hw ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> omega
      · simp [gateCodeWires_eq]; omega
    · intro layer hl g hg
      rcases List.mem_singleton.mp hl with rfl
      rcases List.mem_singleton.mp hg with rfl; rfl
  · have hL1 : 1 ≤ L := by omega
    have hmax : max L 1 = L := Nat.max_eq_left hL1
    rw [hmax] at hanc_lt hdisj
    have hstr : cappedPow2 cap L = 2 ^ L := by rw [cappedPow2_eq, min_eq_right hcap]
    constructor
    · intro layer hl
      simp only [hstr, List.mem_map, List.mem_range] at hl
      rcases hl with ⟨r, hr, rfl⟩
      have hp_le : 2 ^ (L - 1 - r) ≤ cap :=
        le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hcap
      have hp : cappedPow2 cap (L - 1 - r) = 2 ^ (L - 1 - r) := by
        rw [cappedPow2_eq, min_eq_right hp_le]
      have h2p : 2 * 2 ^ (L - 1 - r) ≤ 2 ^ L := by
        calc 2 * 2 ^ (L - 1 - r) = 2 ^ (L - 1 - r + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hrL : (r + 1) * 2 ^ L ≤ L * 2 ^ L := Nat.mul_le_mul_right _ hr
      simp only [hp]
      refine wellFormedGateLayer_toffoli_range (fun j hj ↦ by nlinarith) ?_ ?_
        (fun i _ j _ h ↦ by omega) ?_ ?_ ?_ ?_ ?_
      · intro j hj; unfold binTreeWire; split_ifs with hr0
        · omega
        · have : r * 2 ^ L ≤ L * 2 ^ L := Nat.mul_le_mul_right _ hr.le
          have : (r - 1) * 2 ^ L + 2 ^ L = r * 2 ^ L := by
            conv_rhs => rw [show r = (r - 1) + 1 by omega, Nat.add_mul, one_mul]
          nlinarith
      · intro j hj; unfold binTreeWire; split_ifs with hr0
        · omega
        · have : r * 2 ^ L ≤ L * 2 ^ L := Nat.mul_le_mul_right _ hr.le
          have : (r - 1) * 2 ^ L + 2 ^ L = r * 2 ^ L := by
            conv_rhs => rw [show r = (r - 1) + 1 by omega, Nat.add_mul, one_mul]
          nlinarith
      · intro i _ j _ h; unfold binTreeWire at h; split_ifs at h <;> omega
      · intro i _ j _ h; unfold binTreeWire at h; split_ifs at h <;> omega
      · intro i hi j hj; unfold binTreeWire; split_ifs with hr0
        · rcases hdisj with hd | hd <;> nlinarith
        · have : (r - 1) * 2 ^ L + 2 ^ L = r * 2 ^ L := by
            conv_rhs => rw [show r = (r - 1) + 1 by omega, Nat.add_mul, one_mul]
          nlinarith
      · intro i hi j hj; unfold binTreeWire; split_ifs with hr0
        · rcases hdisj with hd | hd <;> nlinarith
        · have : (r - 1) * 2 ^ L + 2 ^ L = r * 2 ^ L := by
            conv_rhs => rw [show r = (r - 1) + 1 by omega, Nat.add_mul, one_mul]
          nlinarith
      · intro i _ j _; unfold binTreeWire; split_ifs <;> omega
    · intro layer hl g hg
      simp only [List.mem_map, List.mem_range] at hl
      rcases hl with ⟨r, _, rfl⟩
      rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl

lemma readBit_classicalRun_andTreeLayers {m cap inBase ancBase L : ℕ} (hcap : 2 ^ L ≤ cap)
    (hanc_lt : ancBase + max L 1 * 2 ^ L ≤ m)
    (hdisj : inBase + 2 ^ L ≤ ancBase ∨ ancBase + max L 1 * 2 ^ L ≤ inBase)
    {x : Fin m → Bool}
    (hclean : ∀ q, ancBase ≤ q → q < ancBase + max L 1 * 2 ^ L → readBit x q = false) :
    readBit (GateCode.classicalRun (andTreeLayers cap inBase ancBase L).flatten x)
      (binTreeOutWire ancBase (cappedPow2 cap L) L) =
      (List.range (2 ^ L)).all (fun j ↦ readBit x (inBase + j)) ∧
    ∀ q, (q < ancBase ∨ ancBase + max L 1 * 2 ^ L ≤ q) →
      readBit (GateCode.classicalRun (andTreeLayers cap inBase ancBase L).flatten x) q =
        readBit x q := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
  have hstr : cappedPow2 cap L = 2 ^ L := by rw [cappedPow2_eq, min_eq_right hcap]
  unfold andTreeLayers binTreeOutWire
  split_ifs with h0
  · subst h0
    simp only [pow_zero, Nat.max_eq_right (Nat.zero_le 1), one_mul] at hanc_lt hdisj hclean ⊢
    constructor
    · rw [List.flatten_singleton, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
        GateCode.readBit_classicalStep]
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
        Bool.and_true, show ancBase < m by omega, and_self, decide_true, Bool.true_and,
        hclean ancBase le_rfl (by omega), Bool.false_xor]
      simp [List.range_one]
    · intro q hq
      rw [List.flatten_singleton, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
        GateCode.readBit_classicalStep]
      simp only [GateCode.target_mk, GateCode.controls_mk]
      rw [decide_eq_false (by omega), Bool.false_and, Bool.xor_false]
  · have hL1 : 1 ≤ L := by omega
    have hmax : max L 1 = L := Nat.max_eq_left hL1
    rw [hmax] at hanc_lt hdisj hclean ⊢
    simp only [hstr]
    let stepLayer (r : ℕ) : List GateCode :=
      let pairs := cappedPow2 cap (L - 1 - r)
      (List.range pairs).map fun j ↦
        (false, ancBase + r * 2 ^ L + j,
          [binTreeWire inBase ancBase (2 ^ L) r (2 * j),
           binTreeWire inBase ancBase (2 ^ L) r (2 * j + 1)])
    have hind : ∀ t ≤ L,
        let y := GateCode.classicalRun (((List.range t).map stepLayer).flatten) x
        (∀ r < t, ∀ j < 2 ^ (L - 1 - r),
          readBit y (ancBase + r * 2 ^ L + j) =
            (List.range (2 ^ (r + 1))).all fun d ↦ readBit x (inBase + (j * 2 ^ (r + 1) + d))) ∧
        (∀ q, (q < ancBase ∨ ancBase + t * 2 ^ L ≤ q) → readBit y q = readBit x q) := by
      intro t
      induction t with
      | zero => intro _; exact ⟨fun r hr ↦ by omega, fun q _ ↦ rfl⟩
      | succ t ih =>
        intro ht
        have ⟨ih_val, ih_out⟩ := ih (by omega)
        set y₀ := GateCode.classicalRun (((List.range t).map stepLayer).flatten) x
        have hp_le : 2 ^ (L - 1 - t) ≤ cap :=
          le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hcap
        have hp : cappedPow2 cap (L - 1 - t) = 2 ^ (L - 1 - t) := by
          rw [cappedPow2_eq, min_eq_right hp_le]
        have h2p : 2 * 2 ^ (L - 1 - t) ≤ 2 ^ L := by
          calc 2 * 2 ^ (L - 1 - t) = 2 ^ (L - 1 - t + 1) := by rw [pow_succ, mul_comm]
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
        have htL : (t + 1) * 2 ^ L ≤ L * 2 ^ L := Nat.mul_le_mul_right _ ht
        have hsrc_disj : ∀ (b : ℕ), b ≤ 1 → ∀ i < 2 ^ (L - 1 - t), ∀ j < 2 ^ (L - 1 - t),
            ancBase + t * 2 ^ L + i ≠ binTreeWire inBase ancBase (2 ^ L) t (2 * j + b) := by
          intro b hb i hi j hj
          unfold binTreeWire
          split_ifs with ht0
          · rcases hdisj with hd | hd <;> nlinarith
          · have : (t - 1) * 2 ^ L + 2 ^ L = t * 2 ^ L := by
              conv_rhs => rw [show t = (t - 1) + 1 by omega, Nat.add_mul, one_mul]
            nlinarith
        have hrun_q : ∀ q,
            readBit (GateCode.classicalRun (((List.range (t + 1)).map stepLayer).flatten) x) q =
              if ancBase + t * 2 ^ L ≤ q ∧ q < ancBase + t * 2 ^ L + 2 ^ (L - 1 - t) then
                let j := q - (ancBase + t * 2 ^ L)
                readBit y₀ q ^^
                  (readBit y₀ (binTreeWire inBase ancBase (2 ^ L) t (2 * j)) &&
                   readBit y₀ (binTreeWire inBase ancBase (2 ^ L) t (2 * j + 1)))
              else readBit y₀ q := by
          intro q
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
            List.flatten_singleton, GateCode.classicalRun_append]
          simp only [stepLayer, hp]
          rw [readBit_classicalRun_toffoli_range (fun j hj ↦ by nlinarith)
            (fun i _ j _ h ↦ by omega)
            (fun i hi j hj ↦ by simpa using hsrc_disj 0 (by omega) i hi j hj)
            (hsrc_disj 1 le_rfl)]
          by_cases hq : ancBase + t * 2 ^ L ≤ q ∧ q < ancBase + t * 2 ^ L + 2 ^ (L - 1 - t)
          · set j := q - (ancBase + t * 2 ^ L)
            have hfind : ((List.range (2 ^ (L - 1 - t))).find? fun k ↦
                ancBase + t * 2 ^ L + k == q) = some j := by
              rw [List.find?_eq_some_iff_append]
              refine ⟨by simp [j]; omega, List.range j,
                (List.range (2 ^ (L - 1 - t) - 1 - j)).map (· + (j + 1)), ?_, ?_⟩
              · have hsp : 2 ^ (L - 1 - t) = j + (1 + (2 ^ (L - 1 - t) - 1 - j)) := by omega
                conv_lhs => rw [hsp, List.range_add, List.range_add]
                simp [List.map_map, Function.comp_def, add_assoc, add_comm]
              · intro k hk; have := List.mem_range.mp hk; simp; omega
            rw [hfind, ite_eq_left hq]
          · have hnone : ((List.range (2 ^ (L - 1 - t))).find? fun k ↦
                ancBase + t * 2 ^ L + k == q) = none := by
              rw [List.find?_eq_none]
              intro k hk; have := List.mem_range.mp hk; simp; omega
            rw [hnone, ite_eq_right hq]
        constructor
        · intro r hr j hj
          rw [hrun_q]
          by_cases hrt : r = t
          · subst hrt
            rw [ite_eq_left (by omega)]
            have hsub : ancBase + r * 2 ^ L + j - (ancBase + r * 2 ^ L) = j := by omega
            simp only [hsub]
            have hq0 : readBit y₀ (ancBase + r * 2 ^ L + j) = false := by
              rw [ih_out _ (Or.inr (by omega))]
              exact hclean _ (by omega) (by nlinarith)
            rw [hq0, Bool.false_xor]
            have hchild : ∀ b < 2,
                readBit y₀ (binTreeWire inBase ancBase (2 ^ L) r (2 * j + b)) =
                  (List.range (2 ^ r)).all fun d ↦
                    readBit x (inBase + ((2 * j + b) * 2 ^ r + d)) := by
              intro b hb
              unfold binTreeWire
              split_ifs with hr0
              · subst hr0
                rw [ih_out _ (by rcases hdisj with hd | hd <;> [left; right] <;> omega)]
                simp [List.range_one]
              · have h1' := ih_val (r - 1) (by omega) (2 * j + b) (by
                  have hpow : 2 * 2 ^ (L - 1 - r) = 2 ^ (L - 1 - (r - 1)) := by
                    rw [show L - 1 - (r - 1) = (L - 1 - r) + 1 by omega, pow_succ, mul_comm]
                  omega)
                rwa [show r - 1 + 1 = r by omega] at h1'
            rw [show 2 * j = 2 * j + 0 by omega, hchild 0 (by omega), hchild 1 (by omega)]
            have hsplit : List.range (2 ^ (r + 1)) =
                List.range (2 ^ r) ++ (List.range (2 ^ r)).map (2 ^ r + ·) := by
              rw [pow_succ, mul_two, List.range_add]
            rw [hsplit, List.all_append, List.all_map]
            congr 1
            · congr 1; funext d; congr 1; ring_nf
            · congr 1; funext d; simp only [Function.comp_def]; congr 1; ring_nf
          · have hlt : r < t := by omega
            have hnot : ¬(ancBase + t * 2 ^ L ≤ ancBase + r * 2 ^ L + j ∧
                ancBase + r * 2 ^ L + j < ancBase + t * 2 ^ L + 2 ^ (L - 1 - t)) := by
              rintro ⟨hle, _⟩
              have h1' : (r + 1) * 2 ^ L ≤ t * 2 ^ L := Nat.mul_le_mul_right _ hlt
              have h2' : j < 2 ^ L := lt_of_lt_of_le hj
                (Nat.pow_le_pow_right (by norm_num) (by omega))
              nlinarith
            rw [ite_eq_right hnot]
            exact ih_val r hlt j hj
        · intro q hq
          rw [hrun_q]
          have hnot : ¬(ancBase + t * 2 ^ L ≤ q ∧ q < ancBase + t * 2 ^ L + 2 ^ (L - 1 - t)) := by
            rcases hq with hq | hq
            · omega
            · have : (t + 1) * 2 ^ L = t * 2 ^ L + 2 ^ L := by rw [Nat.add_mul, one_mul]
              omega
          rw [ite_eq_right hnot]
          exact ih_out q (by
            rcases hq with hq | hq
            · exact Or.inl hq
            · exact Or.inr (by
                have : t * 2 ^ L ≤ (t + 1) * 2 ^ L := Nat.mul_le_mul_right _ (Nat.le_succ t)
                omega))
    have ⟨hval, hout⟩ := hind L le_rfl
    refine ⟨?_, hout⟩
    have h0' := hval (L - 1) (by omega) 0 (by simp)
    simpa [show L - 1 + 1 = L by omega] using h0'

/-- Polynomial-time computability of `xorTreeLayers`. -/
lemma computableInPolyTime_xorTreeLayers {α : Type} {enc : α ↪ List Bool}
    {cap inBase ancBase L : α → ℕ}
    (hcap : ComputableInPolyTime cap enc encUnary)
    (hin : ComputableInPolyTime inBase enc encUnary)
    (hanc : ComputableInPolyTime ancBase enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) :
    ComputableInPolyTime (fun a ↦ xorTreeLayers (cap a) (inBase a) (ancBase a) (L a))
      enc (encList (encList encGateCode)) := by
  have hcond : ComputableInPolyTime (fun a ↦ decide (L a = 0)) enc encBool := by fun_prop
  have hzero : ComputableInPolyTime (fun a ↦ [[((false, ancBase a, [inBase a]) : GateCode)]])
      enc (encList (encList encGateCode)) := by fun_prop
  have hstr : ComputableInPolyTime (fun a ↦ cappedPow2 (cap a) (L a)) enc encUnary :=
    computableInPolyTime_cappedPow2.comp (hcap.prod hL)
  have hstep : ComputableInPolyTime
      (fun p : α × ℕ ↦
        let stride := cappedPow2 (cap p.1) (L p.1)
        let pairs := cappedPow2 (cap p.1) (L p.1 - 1 - p.2)
        [ (List.range pairs).map fun j ↦
            ((false, ancBase p.1 + p.2 * stride + j,
              [binTreeWire (inBase p.1) (ancBase p.1) stride p.2 (2 * j)]) : GateCode),
          (List.range pairs).map fun j ↦
            ((false, ancBase p.1 + p.2 * stride + j,
              [binTreeWire (inBase p.1) (ancBase p.1) stride p.2 (2 * j + 1)]) : GateCode) ])
      (encPair enc encUnary) (encList (encList encGateCode)) := by
    let encP := encPair enc encUnary
    have hp1 : ComputableInPolyTime (fun p : α × ℕ ↦ p.1) encP enc := ComputableInPolyTime.id'.fst'
    have hr : ComputableInPolyTime (fun p : α × ℕ ↦ p.2) encP encUnary :=
      ComputableInPolyTime.id'.snd'
    have hL1 := hL.comp hp1
    have hstr1 := hstr.comp hp1
    have hpairs : ComputableInPolyTime
        (fun p : α × ℕ ↦ cappedPow2 (cap p.1) (L p.1 - 1 - p.2)) encP encUnary :=
      computableInPolyTime_cappedPow2.comp ((hcap.comp hp1).prod (by fun_prop))
    have hmk : ∀ b : ℕ, ComputableInPolyTime
        (fun q : (α × ℕ) × ℕ ↦
          ((false, ancBase q.1.1 + q.1.2 * cappedPow2 (cap q.1.1) (L q.1.1) + q.2,
            [binTreeWire (inBase q.1.1) (ancBase q.1.1)
              (cappedPow2 (cap q.1.1) (L q.1.1)) q.1.2 (2 * q.2 + b)]) : GateCode))
        (encPair encP encUnary) encGateCode := fun b ↦ by
      have hq1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ q.1) (encPair encP encUnary) encP :=
        ComputableInPolyTime.id'.fst'
      have hj : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ q.2) (encPair encP encUnary) encUnary :=
        ComputableInPolyTime.id'.snd'
      have ha' := hp1.comp hq1
      have hr' := hr.comp hq1
      have hstr' := hstr1.comp hq1
      have hbw : ComputableInPolyTime
          (fun q : (α × ℕ) × ℕ ↦
            binTreeWire (inBase q.1.1) (ancBase q.1.1)
              (cappedPow2 (cap q.1.1) (L q.1.1)) q.1.2 (2 * q.2 + b))
          (encPair encP encUnary) encUnary := by
        have hc0 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ decide (q.1.2 = 0))
            (encPair encP encUnary) encBool := by fun_prop
        have ht : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ inBase q.1.1 + (2 * q.2 + b))
            (encPair encP encUnary) encUnary := by have := hin.comp ha'; fun_prop
        have hf : ComputableInPolyTime
            (fun q : (α × ℕ) × ℕ ↦
              ancBase q.1.1 + (q.1.2 - 1) * cappedPow2 (cap q.1.1) (L q.1.1) + (2 * q.2 + b))
            (encPair encP encUnary) encUnary := by have := hanc.comp ha'; fun_prop
        have heq : (fun q : (α × ℕ) × ℕ ↦
              binTreeWire (inBase q.1.1) (ancBase q.1.1)
                (cappedPow2 (cap q.1.1) (L q.1.1)) q.1.2 (2 * q.2 + b)) =
            fun q ↦ if decide (q.1.2 = 0) then inBase q.1.1 + (2 * q.2 + b)
              else ancBase q.1.1 + (q.1.2 - 1) * cappedPow2 (cap q.1.1) (L q.1.1) +
                (2 * q.2 + b) := by
          funext q; simp [binTreeWire]
        rw [heq]
        exact ComputableInPolyTime.ite' hc0 ht hf
      have hanc' := hanc.comp ha'
      fun_prop
    have hm0 := ComputableInPolyTime.mapWith (by simpa using hmk 0) ComputableInPolyTime.id'
      (hpairs.trans ComputableInPolyTime.range)
    have hm1 := ComputableInPolyTime.mapWith (hmk 1) ComputableInPolyTime.id'
      (hpairs.trans ComputableInPolyTime.range)
    exact ComputableInPolyTime.cons' hm0
      (ComputableInPolyTime.cons' hm1 (ComputableInPolyTime.const []))
  have hmain := ComputableInPolyTime.flatMapWithInput
    (f := fun a r ↦
      let stride := cappedPow2 (cap a) (L a)
      let pairs := cappedPow2 (cap a) (L a - 1 - r)
      [ (List.range pairs).map fun j ↦
          ((false, ancBase a + r * stride + j,
            [binTreeWire (inBase a) (ancBase a) stride r (2 * j)]) : GateCode),
        (List.range pairs).map fun j ↦
          ((false, ancBase a + r * stride + j,
            [binTreeWire (inBase a) (ancBase a) stride r (2 * j + 1)]) : GateCode) ])
    (hL.trans ComputableInPolyTime.range) hstep
  have hfun : (fun a ↦ xorTreeLayers (cap a) (inBase a) (ancBase a) (L a)) =
      fun a ↦ if decide (L a = 0) then [[(false, ancBase a, [inBase a])]]
        else (List.range (L a)).flatMap fun r ↦
          let stride := cappedPow2 (cap a) (L a)
          let pairs := cappedPow2 (cap a) (L a - 1 - r)
          [ (List.range pairs).map fun j ↦
              (false, ancBase a + r * stride + j,
                [binTreeWire (inBase a) (ancBase a) stride r (2 * j)]),
            (List.range pairs).map fun j ↦
              (false, ancBase a + r * stride + j,
                [binTreeWire (inBase a) (ancBase a) stride r (2 * j + 1)]) ] := by
    funext a; simp [xorTreeLayers]
  rw [hfun]
  exact ComputableInPolyTime.ite' hcond hzero hmain

/-- Polynomial-time computability of `andTreeLayers`. -/
lemma computableInPolyTime_andTreeLayers {α : Type} {enc : α ↪ List Bool}
    {cap inBase ancBase L : α → ℕ}
    (hcap : ComputableInPolyTime cap enc encUnary)
    (hin : ComputableInPolyTime inBase enc encUnary)
    (hanc : ComputableInPolyTime ancBase enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) :
    ComputableInPolyTime (fun a ↦ andTreeLayers (cap a) (inBase a) (ancBase a) (L a))
      enc (encList (encList encGateCode)) := by
  have hcond : ComputableInPolyTime (fun a ↦ decide (L a = 0)) enc encBool := by fun_prop
  have hzero : ComputableInPolyTime (fun a ↦ [[((false, ancBase a, [inBase a]) : GateCode)]])
      enc (encList (encList encGateCode)) := by fun_prop
  have hstr : ComputableInPolyTime (fun a ↦ cappedPow2 (cap a) (L a)) enc encUnary :=
    computableInPolyTime_cappedPow2.comp (hcap.prod hL)
  have hstep : ComputableInPolyTime
      (fun p : α × ℕ ↦
        let stride := cappedPow2 (cap p.1) (L p.1)
        let pairs := cappedPow2 (cap p.1) (L p.1 - 1 - p.2)
        (List.range pairs).map fun j ↦
          ((false, ancBase p.1 + p.2 * stride + j,
            [binTreeWire (inBase p.1) (ancBase p.1) stride p.2 (2 * j),
             binTreeWire (inBase p.1) (ancBase p.1) stride p.2 (2 * j + 1)]) : GateCode))
      (encPair enc encUnary) (encList encGateCode) := by
    let encP := encPair enc encUnary
    have hp1 : ComputableInPolyTime (fun p : α × ℕ ↦ p.1) encP enc := ComputableInPolyTime.id'.fst'
    have hr : ComputableInPolyTime (fun p : α × ℕ ↦ p.2) encP encUnary :=
      ComputableInPolyTime.id'.snd'
    have hL1 := hL.comp hp1
    have hstr1 := hstr.comp hp1
    have hpairs : ComputableInPolyTime
        (fun p : α × ℕ ↦ cappedPow2 (cap p.1) (L p.1 - 1 - p.2)) encP encUnary :=
      computableInPolyTime_cappedPow2.comp ((hcap.comp hp1).prod (by fun_prop))
    have hbw_fn : ∀ b : ℕ, ComputableInPolyTime
        (fun q : (α × ℕ) × ℕ ↦
          binTreeWire (inBase q.1.1) (ancBase q.1.1)
            (cappedPow2 (cap q.1.1) (L q.1.1)) q.1.2 (2 * q.2 + b))
        (encPair encP encUnary) encUnary := fun b ↦ by
      have hq1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ q.1) (encPair encP encUnary) encP :=
        ComputableInPolyTime.id'.fst'
      have hj : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ q.2) (encPair encP encUnary) encUnary :=
        ComputableInPolyTime.id'.snd'
      have ha' := hp1.comp hq1
      have hr' := hr.comp hq1
      have hstr' := hstr1.comp hq1
      have hc0 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ decide (q.1.2 = 0))
          (encPair encP encUnary) encBool := by fun_prop
      have ht : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ inBase q.1.1 + (2 * q.2 + b))
          (encPair encP encUnary) encUnary := by have := hin.comp ha'; fun_prop
      have hf : ComputableInPolyTime
          (fun q : (α × ℕ) × ℕ ↦
            ancBase q.1.1 + (q.1.2 - 1) * cappedPow2 (cap q.1.1) (L q.1.1) + (2 * q.2 + b))
          (encPair encP encUnary) encUnary := by have := hanc.comp ha'; fun_prop
      have heq : (fun q : (α × ℕ) × ℕ ↦
            binTreeWire (inBase q.1.1) (ancBase q.1.1)
              (cappedPow2 (cap q.1.1) (L q.1.1)) q.1.2 (2 * q.2 + b)) =
          fun q ↦ if decide (q.1.2 = 0) then inBase q.1.1 + (2 * q.2 + b)
            else ancBase q.1.1 + (q.1.2 - 1) * cappedPow2 (cap q.1.1) (L q.1.1) +
              (2 * q.2 + b) := by
        funext q; simp [binTreeWire]
      rw [heq]
      exact ComputableInPolyTime.ite' hc0 ht hf
    have hgate : ComputableInPolyTime
        (fun q : (α × ℕ) × ℕ ↦
          ((false, ancBase q.1.1 + q.1.2 * cappedPow2 (cap q.1.1) (L q.1.1) + q.2,
            [binTreeWire (inBase q.1.1) (ancBase q.1.1)
               (cappedPow2 (cap q.1.1) (L q.1.1)) q.1.2 (2 * q.2),
             binTreeWire (inBase q.1.1) (ancBase q.1.1)
               (cappedPow2 (cap q.1.1) (L q.1.1)) q.1.2 (2 * q.2 + 1)]) : GateCode))
        (encPair encP encUnary) encGateCode := by
      have hq1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ q.1) (encPair encP encUnary) encP :=
        ComputableInPolyTime.id'.fst'
      have hj : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ q.2) (encPair encP encUnary) encUnary :=
        ComputableInPolyTime.id'.snd'
      have ha' := hp1.comp hq1
      have hr' := hr.comp hq1
      have hstr' := hstr1.comp hq1
      have hanc' := hanc.comp ha'
      have hb0 : ComputableInPolyTime
          (fun q : (α × ℕ) × ℕ ↦
            binTreeWire (inBase q.1.1) (ancBase q.1.1)
              (cappedPow2 (cap q.1.1) (L q.1.1)) q.1.2 (2 * q.2))
          (encPair encP encUnary) encUnary := by simpa using hbw_fn 0
      have hb1 := hbw_fn 1
      fun_prop
    exact ComputableInPolyTime.mapWith hgate ComputableInPolyTime.id'
      (hpairs.trans ComputableInPolyTime.range)
  have hmain := ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id'
    (hL.trans ComputableInPolyTime.range)
  have hfun : (fun a ↦ andTreeLayers (cap a) (inBase a) (ancBase a) (L a)) =
      fun a ↦ if decide (L a = 0) then [[(false, ancBase a, [inBase a])]]
        else (List.range (L a)).map fun r ↦
          let stride := cappedPow2 (cap a) (L a)
          let pairs := cappedPow2 (cap a) (L a - 1 - r)
          (List.range pairs).map fun j ↦
            (false, ancBase a + r * stride + j,
              [binTreeWire (inBase a) (ancBase a) stride r (2 * j),
               binTreeWire (inBase a) (ancBase a) stride r (2 * j + 1)]) := by
    funext a; simp [andTreeLayers]
  rw [hfun]
  exact ComputableInPolyTime.ite' hcond hzero hmain


/-! ### Part 4: Layered Bennett Phase Kickback (`phaseKickbackLayers`) -/

/-- Compute classical layers `gs`, apply `Z = H X H` on `kick`, and uncompute `gs` in reverse. -/
@[expose] def phaseKickbackLayers (gs : List (List GateCode)) (kick : ℕ) : List (List GateCode) :=
  gs ++ [[(true, kick, [])], [(false, kick, [])], [(true, kick, [])]] ++
    gs.reverse.map List.reverse

lemma length_phaseKickbackLayers (gs : List (List GateCode)) (kick : ℕ) :
    (phaseKickbackLayers gs kick).length = 2 * gs.length + 3 := by
  simp [phaseKickbackLayers]; omega

lemma wellFormed_phaseKickbackLayers {m : ℕ} {gs : List (List GateCode)} {kick : ℕ}
    (hgs : ∀ layer ∈ gs, WellFormedGateLayer m layer) (hk : kick < m) :
    ∀ layer ∈ phaseKickbackLayers gs kick, WellFormedGateLayer m layer := by
  intro layer hl
  simp only [phaseKickbackLayers, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_reverse] at hl
  rcases hl with (h | (rfl | rfl | rfl)) | ⟨L, hL, rfl⟩
  · exact hgs layer h
  · rw [wellFormedGateLayer_iff]
    exact ⟨fun g hg ↦ by rcases List.mem_singleton.mp hg with rfl; exact ⟨hk, rfl⟩,
      by simp [gateCodeWires_eq]⟩
  · rw [wellFormedGateLayer_iff]
    exact ⟨fun g hg ↦ by
        rcases List.mem_singleton.mp hg with rfl
        exact ⟨by simp, by simp, fun w hw ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact hk⟩,
      by simp [gateCodeWires_eq]⟩
  · rw [wellFormedGateLayer_iff]
    exact ⟨fun g hg ↦ by rcases List.mem_singleton.mp hg with rfl; exact ⟨hk, rfl⟩,
      by simp [gateCodeWires_eq]⟩
  · exact wellFormedGateLayer_reverse (hgs L hL)

lemma eval_phaseKickbackLayers {m : ℕ} {gs : List (List GateCode)} {kick : ℕ}
    (hcl : GateCode.IsClassical m gs.flatten) (hk : kick < m) (ψ : Qubits m)
    (y : Fin m → Bool) :
    (Circuit.eval (Circuit.ofCodes m (phaseKickbackLayers gs kick).flatten) ψ).ofLp y =
      (if readBit (GateCode.classicalRun gs.flatten y) kick then (-1 : ℂ) else 1) * ψ.ofLp y := by
  have hflat : (phaseKickbackLayers gs kick).flatten =
      GateCode.phaseOracleCodes gs.flatten kick := by
    simp only [phaseKickbackLayers, GateCode.phaseOracleCodes, GateCode.zCodes,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.cons_append, List.nil_append, flatten_reverse_map_reverse]
  rw [hflat]
  exact Circuit.eval_ofCodes_phaseOracleCodes hcl hk ψ y

lemma computableInPolyTime_phaseKickbackLayers {α : Type} {enc : α ↪ List Bool}
    {gs : α → List (List GateCode)} {kick : α → ℕ}
    (hgs : ComputableInPolyTime gs enc (encList (encList encGateCode)))
    (hk : ComputableInPolyTime kick enc encUnary) :
    ComputableInPolyTime (fun a ↦ phaseKickbackLayers (gs a) (kick a))
      enc (encList (encList encGateCode)) := by
  unfold phaseKickbackLayers
  have hmid : ComputableInPolyTime (fun a ↦
      [[((true, kick a, []) : GateCode)],
       [((false, kick a, []) : GateCode)],
       [((true, kick a, []) : GateCode)]]) enc (encList (encList encGateCode)) := by fun_prop
  have hrev : ComputableInPolyTime (fun L : List (List GateCode) ↦ L.reverse.map List.reverse)
      (encList (encList encGateCode)) (encList (encList encGateCode)) := by fun_prop
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hgs hmid) (hrev.comp hgs)

end Papers.arxiv_2608_19158
