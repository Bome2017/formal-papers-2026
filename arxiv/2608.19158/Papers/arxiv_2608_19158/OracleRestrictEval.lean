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

public import Papers.arxiv_2608_19158.OracleRestrictCore

import CslibFrontier.Computability.Circuit.Quantum.PhaseOracle
import Mathlib.Data.List.GetD

/-!
# Classical Sandwich Semantics and `slotRestrictPreLayers` Evaluation

This module proves the exact quantum soundness of the polylogarithmic-depth oracle-restriction
compiler `restrictCircuit C π` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
1. `eval_parallelZLayers` and `eval_classicalQuerySandwich`: general exact semantics of parallel
   phase-kickback and classical-conjugated query sandwiches (reused in `OracleHashSubst.lean`).
2. `classicalRun_slotRestrictPreLayers`: exact classical evaluation of all 11 stages of the
   per-slot restriction pre-computation gadget.

## Main results

* `Papers.arxiv_2608_19158.eval_parallelZLayers`, `eval_classicalQuerySandwich`.
* `Papers.arxiv_2608_19158.target_mem_slotRestrictPreLayers`,
  `Papers.arxiv_2608_19158.classicalRun_slotRestrictPreLayers`.
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.Quantum Cslib.BitString

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Parallel `Z`-Layer and Classical-Conjugated Query-Sandwich Semantics -/

/-- Equal circuit matrices induce identical quantum state evolutions. -/
lemma eval_eq_of_matrix_eq {m : ℕ} {C₁ C₂ : Circuit m} (h : C₁.matrix = C₂.matrix)
    (ψ : Qubits m) :
    Circuit.eval C₁ ψ = Circuit.eval C₂ ψ := by
  have hdec : ψ = ∑ x : Fin m → Bool, ψ.ofLp x • ket x := by
    ext y
    change ψ.ofLp y = (∑ x : Fin m → Bool, ψ.ofLp x • ket x).ofLp y
    have hsum : (∑ x : Fin m → Bool, ψ.ofLp x • ket x).ofLp y =
        ∑ x : Fin m → Bool, ψ.ofLp x * (ket x).ofLp y := by
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
    rw [hsum, Finset.sum_eq_single y]
    · simp [ket_apply]
    · intro x _ hxy; simp [ket_apply, hxy.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hdec, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  ext y
  rw [Circuit.eval_ket_apply, Circuit.eval_ket_apply, h]

/-- Exact diagonal action of `parallelZLayers kicks` on pairwise distinct wires `< m`. -/
lemma eval_parallelZLayers {m : ℕ} {kicks : List ℕ}
    (hnd : kicks.Nodup) (hlt : ∀ k ∈ kicks, k < m) (ψ : Qubits m) (z : Fin m → Bool) :
    (Circuit.eval (Circuit.ofCodes m (parallelZLayers kicks).flatten) ψ).ofLp z =
      (kicks.map fun k ↦ if readBit z k then (-1 : ℂ) else 1).prod * ψ.ofLp z := by
  let blocks : List (List (List GateCode)) :=
    kicks.map fun k ↦ [[((true, k, []) : GateCode)], [(false, k, [])], [(true, k, [])]]
  have htr : (Circuit.ofCodes m (transposeBlocks 3 blocks).flatten).matrix =
      (Circuit.ofCodes m (blocks.flatMap List.flatten)).matrix := by
    refine ofCodes_transpose_eq_flatMap 3 blocks ?_ ?_
    · intro B hB; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hB; rfl
    · rw [List.pairwise_map]
      refine hnd.imp fun {k₁ k₂} hne l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂ ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl₁ hl₂
      rcases hl₁ with rfl | rfl | rfl <;> rcases hl₂ with rfl | rfl | rfl <;>
        simp only [List.mem_singleton] at hg₁ hg₂ <;> subst hg₁ hg₂ <;>
        simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂ <;>
        subst hw₁ hw₂ <;> exact hne rfl
  have hlhs : (transposeBlocks 3 blocks).flatten = (parallelZLayers kicks).flatten := by
    simp only [transposeBlocks_eq, blocks, parallelZLayers_eq, List.range_succ, List.range_zero,
      List.nil_append, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil,
      List.flatMap_map, List.getD_cons_zero, List.getD_cons_succ, List.append_assoc]
    have hf : ∀ (l : List ℕ) (f : ℕ → GateCode), (l.flatMap fun k ↦ [f k]) = l.map f :=
      fun l f ↦ by
        induction l with
        | nil => rfl
        | cons a t ih => simp [ih]
    simp [hf]
  have hrhs : blocks.flatMap List.flatten = kicks.flatMap GateCode.zCodes := by
    simp only [blocks, List.flatMap_map]
    refine List.flatMap_congr fun k _ ↦ ?_
    simp [GateCode.zCodes]
  rw [← hlhs, eval_eq_of_matrix_eq htr, hrhs]
  clear blocks htr hlhs hrhs hnd
  induction kicks generalizing ψ with
  | nil => simp [Circuit.eval_nil]
  | cons k rest ih =>
    rw [List.flatMap_cons, Circuit.ofCodes_append, Circuit.eval_append,
      ih (fun j hj ↦ hlt j (List.mem_cons_of_mem _ hj)),
      Circuit.eval_ofCodes_zCodes (hlt k (List.mem_cons_self ..)),
      List.map_cons, List.prod_cons]
    ring

/-- Running a list of gate-only `OracleLayer.gates` layers equals evaluating their flattened
`Circuit.ofCodes`. -/
lemma runLayers_gates_map {W : ℕ} (O : Oracle) (gs : List (List GateCode)) (ψ : Qubits W) :
    LayeredOracleCircuit.runLayers W O (gs.map OracleLayer.gates) ψ =
      Circuit.eval (Circuit.ofCodes W gs.flatten) ψ := by
  induction gs generalizing ψ with
  | nil => simp [LayeredOracleCircuit.runLayers_nil, Circuit.eval_nil]
  | cons l rest ih =>
    rw [List.map_cons, LayeredOracleCircuit.runLayers_cons, OracleLayer.eval_gates, ih,
      List.flatten_cons, Circuit.ofCodes_append, Circuit.eval_append]

/-- Exact diagonal semantics of a classical-conjugated query + parallel-`Z` sandwich:
`preGs ++ [.query slots'] ++ parallelZLayers kicks ++ preGs.rev`. -/
lemma eval_classicalQuerySandwich {totalW : ℕ} (O : Oracle)
    {preGs : List (List GateCode)} (hcl : GateCode.IsClassical totalW preGs.flatten)
    (slots' : List OracleSlot) {kicks : List ℕ}
    (hnd : kicks.Nodup) (hlt : ∀ k ∈ kicks, k < totalW)
    (ψ : Qubits totalW) (z : Fin totalW → Bool) :
    (LayeredOracleCircuit.runLayers totalW O
      (preGs.map OracleLayer.gates ++ [.query slots'] ++
        (parallelZLayers kicks).map OracleLayer.gates ++
        (preGs.reverse.map List.reverse).map OracleLayer.gates) ψ).ofLp z =
      OracleLayer.slotsPhase O (GateCode.classicalRun preGs.flatten z) slots' *
        (kicks.map fun k ↦
          if readBit (GateCode.classicalRun preGs.flatten z) k then (-1 : ℂ) else 1).prod *
        ψ.ofLp z := by
  rw [LayeredOracleCircuit.runLayers_append, LayeredOracleCircuit.runLayers_append,
    LayeredOracleCircuit.runLayers_append, runLayers_gates_map, flatten_reverse_map_reverse,
    runLayers_gates_map, LayeredOracleCircuit.runLayers_cons, LayeredOracleCircuit.runLayers_nil,
    OracleLayer.eval_query, runLayers_gates_map,
    Circuit.eval_ofCodes_apply hcl.reverse, GateCode.classicalUnrun_reverse,
    eval_parallelZLayers hnd hlt, OracleLayer.slotsPhaseIsometry_apply,
    Circuit.eval_ofCodes_apply hcl, GateCode.classicalUnrun_classicalRun hcl]
  ring

/-! ### Part 2: Classical Evaluation of `slotRestrictPreLayers` -/

private lemma foldl_xor_eq_any_of_unique {n : ℕ} (f : ℕ → Bool)
    (huniq : ∀ i < n, ∀ j < n, f i = true → f j = true → i = j) :
    ((List.range n).map f).foldl xor false = (List.range n).any f := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    rw [ih fun i hi j hj ↦ huniq i (by omega) j (by omega)]
    cases hfk : f k with
    | false => simp
    | true =>
      have hnone : (List.range k).any f = false := by
        rw [List.any_eq_false]
        intro i hi
        have hik := List.mem_range.mp hi
        cases hfi : f i with
        | false => simp
        | true =>
          have := huniq i (by omega) k (by omega) hfi hfk
          omega
      simp [hnone]

private lemma readBit_classicalRun_eq_of_forall_target_ne {m : ℕ} {gs : List GateCode} {q : ℕ}
    (hne : ∀ g ∈ gs, g.2.1 ≠ q) (x : Fin m → Bool) :
    readBit (GateCode.classicalRun gs x) q = readBit x q := by
  induction gs generalizing x with
  | nil => rfl
  | cons g rest ih =>
    rw [GateCode.classicalRun_cons, ih fun g' hg' ↦ hne g' (List.mem_cons_of_mem _ hg')]
    rw [GateCode.readBit_classicalStep]
    have hg : g.2.1 ≠ q := hne g (List.mem_cons_self ..)
    have hq : ¬(q = g.target ∧ g.target < m) := fun h ↦ hg h.1.symm
    rw [decide_eq_false hq, Bool.false_and, Bool.xor_false]

private lemma target_mem_fanOutTreeLayers {cap src dstBase L : ℕ} (hcap : 2 ^ L ≤ cap)
    {l : List GateCode} (hl : l ∈ fanOutTreeLayers cap src dstBase L)
    {g : GateCode} (hg : g ∈ l) :
    dstBase ≤ g.2.1 ∧ g.2.1 < dstBase + 2 ^ L := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
  simp only [fanOutTreeLayers_eq, List.mem_cons, List.mem_map, List.mem_range] at hl
  rcases hl with rfl | ⟨r, hr, rfl⟩
  · rcases List.mem_singleton.mp hg with rfl; dsimp only; exact ⟨le_rfl, by omega⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj' := List.mem_range.mp hj
    have hpr : cappedPow2 cap r = 2 ^ r := by
      rw [cappedPow2_eq, min_eq_right (le_trans (Nat.pow_le_pow_right (by norm_num) hr.le) hcap)]
    rw [hpr] at hj' ⊢
    have h2 : 2 * 2 ^ r ≤ 2 ^ L := by
      calc 2 * 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ, mul_comm]
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hr
    dsimp only; exact ⟨by omega, by omega⟩

private lemma target_mem_andTreeLayers {cap inBase ancBase L : ℕ} (hcap : 2 ^ L ≤ cap)
    {l : List GateCode} (hl : l ∈ andTreeLayers cap inBase ancBase L)
    {g : GateCode} (hg : g ∈ l) :
    ancBase ≤ g.2.1 ∧ g.2.1 < ancBase + max L 1 * 2 ^ L := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
  simp only [andTreeLayers_eq] at hl
  split_ifs at hl with h0
  · subst h0
    rcases List.mem_singleton.mp hl with rfl
    rcases List.mem_singleton.mp hg with rfl
    exact ⟨le_rfl, by simp⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    have hr' := List.mem_range.mp hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj' := List.mem_range.mp hj
    have hstr : cappedPow2 cap L = 2 ^ L := by rw [cappedPow2_eq, min_eq_right hcap]
    have hp : cappedPow2 cap (L - 1 - r) = 2 ^ (L - 1 - r) := by
      rw [cappedPow2_eq,
        min_eq_right (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hcap)]
    rw [hstr]
    rw [hp] at hj'
    have h2p : 2 ^ (L - 1 - r) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : (r + 1) * 2 ^ L ≤ max L 1 * 2 ^ L := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hmul
    dsimp only; exact ⟨by omega, by omega⟩

private lemma target_mem_xorTreeLayers {cap inBase ancBase L : ℕ} (hcap : 2 ^ L ≤ cap)
    {l : List GateCode} (hl : l ∈ xorTreeLayers cap inBase ancBase L)
    {g : GateCode} (hg : g ∈ l) :
    ancBase ≤ g.2.1 ∧ g.2.1 < ancBase + max L 1 * 2 ^ L := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
  simp only [xorTreeLayers_eq] at hl
  split_ifs at hl with h0
  · subst h0
    rcases List.mem_singleton.mp hl with rfl
    rcases List.mem_singleton.mp hg with rfl
    exact ⟨le_rfl, by simp⟩
  · obtain ⟨r, hr, hl'⟩ := List.mem_flatMap.mp hl
    have hr' := List.mem_range.mp hr
    have hstr : cappedPow2 cap L = 2 ^ L := by rw [cappedPow2_eq, min_eq_right hcap]
    have hp : cappedPow2 cap (L - 1 - r) = 2 ^ (L - 1 - r) := by
      rw [cappedPow2_eq,
        min_eq_right (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hcap)]
    have h2p : 2 ^ (L - 1 - r) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : (r + 1) * 2 ^ L ≤ max L 1 * 2 ^ L := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hmul
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl <;> (
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      have hj' := List.mem_range.mp hj
      rw [hstr]
      rw [hp] at hj'
      dsimp only; exact ⟨by omega, by omega⟩)

/-- Every gate in `slotRestrictPreLayers` targets a wire strictly inside the slot's ancilla bank
`[base, base + restrictSlotStride m πm.length)`. -/
lemma target_mem_slotRestrictPreLayers {m : ℕ} {πm : List (List Bool × Bool)}
    {s : OracleSlot} {base : ℕ} (hK : 1 ≤ πm.length)
    {l : List GateCode} (hl : l ∈ slotRestrictPreLayers m πm s base)
    {g : GateCode} (hg : g ∈ l) :
    base ≤ g.2.1 ∧ g.2.1 < base + restrictSlotStride m πm.length := by
  simp only [slotRestrictPreLayers_eq] at hl
  simp only [restrictSlotStride_eq]
  set K := πm.length
  set Lk := Nat.clog 2 K
  set capK := 2 * K + 2
  set Pk := cappedPow2 capK Lk
  set Lm := Nat.clog 2 (m + 1)
  set capM := 2 * (m + 1) + 2
  set Pm := cappedPow2 capM Lm
  set Lm2 := Nat.clog 2 (m + 2)
  set capM2 := 2 * (m + 2) + 2
  set Pm2 := cappedPow2 capM2 Lm2
  have hcapK : 2 ^ Lk ≤ capK := two_pow_clog_le_two_mul_add_two K
  have hcapM : 2 ^ Lm ≤ capM := two_pow_clog_le_two_mul_add_two (m + 1)
  have hcapM2 : 2 ^ Lm2 ≤ capM2 := two_pow_clog_le_two_mul_add_two (m + 2)
  have hPk : Pk = 2 ^ Lk := by dsimp only [Pk]; rw [cappedPow2_eq, min_eq_right hcapK]
  have hPm : Pm = 2 ^ Lm := by dsimp only [Pm]; rw [cappedPow2_eq, min_eq_right hcapM]
  have hPm2 : Pm2 = 2 ^ Lm2 := by dsimp only [Pm2]; rw [cappedPow2_eq, min_eq_right hcapM2]
  have hKPk : K ≤ Pk := by rw [hPk]; exact Nat.le_pow_clog one_lt_two K
  have hmPm : m + 1 ≤ Pm := by rw [hPm]; exact Nat.le_pow_clog one_lt_two (m + 1)
  have hm2Pm2 : m + 2 ≤ Pm2 := by rw [hPm2]; exact Nat.le_pow_clog one_lt_two (m + 2)
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with ((((((h | (rfl | rfl)) | h) | (rfl | rfl)) | h) | (rfl | rfl)) | h) | (rfl | rfl)
  · obtain ⟨B, hB, l', hl', hgl⟩ := mem_gateCodeWires_of_mem_transposeBlocks h hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
    have hb' := List.mem_range.mp hb
    have ht := target_mem_fanOutTreeLayers hcapK hl' hgl
    have h1 : (b + 1) * Pk ≤ (m + 1) * Pk := Nat.mul_le_mul_right _ hb'
    rw [Nat.add_mul, one_mul] at h1
    rw [← hPk] at ht; omega
  · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hg
    have hidx' := List.mem_range.mp hidx
    have hq : idx / (m + 1) < K := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hr : idx % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
    have h1 : (idx / (m + 1) + 1) * Pm ≤ K * Pm := Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul, one_mul] at h1; dsimp only; omega
  · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hg
    have hidx' := List.mem_range.mp (List.mem_filter.mp hidx).1; dsimp only; omega
  · obtain ⟨B, hB, l', hl', hgl⟩ := mem_gateCodeWires_of_mem_transposeBlocks h hg
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hB
    have hk' := List.mem_range.mp hk
    have ht := target_mem_andTreeLayers hcapM hl' hgl
    have h1 : (k + 1) * (max Lm 1 * Pm) ≤ K * (max Lm 1 * Pm) := Nat.mul_le_mul_right _ hk'
    rw [Nat.add_mul, one_mul] at h1
    rw [← hPm] at ht; omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
    have hk' := List.mem_range.mp hk; dsimp only; omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
    have hk' := List.mem_range.mp (List.mem_filter.mp hk).1; dsimp only; omega
  · obtain ⟨B, hB, l', hl', hgl⟩ := mem_gateCodeWires_of_mem_transposeBlocks h hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl <;> (
      have ht := target_mem_xorTreeLayers hcapK hl' hgl
      rw [← hPk] at ht; omega)
  · rcases List.mem_singleton.mp hg with rfl; dsimp only; omega
  · rcases List.mem_singleton.mp hg with rfl; dsimp only; omega
  · have ht := target_mem_fanOutTreeLayers hcapM2 h hg; rw [← hPm2] at ht; omega
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
    have hb' := List.mem_range.mp hb; dsimp only; omega
  · rcases List.mem_singleton.mp hg with rfl; dsimp only; omega

/-- Every wire outside `[base, base + restrictSlotStride m πm.length)` is preserved by
`slotRestrictPreLayers`. -/
lemma readBit_classicalRun_slotRestrictPreLayers_outside {totalW m : ℕ}
    {πm : List (List Bool × Bool)} {s : OracleSlot} {base : ℕ} (hK : 1 ≤ πm.length)
    (x : Fin totalW → Bool) {q : ℕ}
    (hq : q < base ∨ base + restrictSlotStride m πm.length ≤ q) :
    readBit (GateCode.classicalRun (slotRestrictPreLayers m πm s base).flatten x) q =
      readBit x q := by
  refine readBit_classicalRun_eq_of_forall_target_ne (fun g hg ↦ ?_) x
  obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hg
  have ht := target_mem_slotRestrictPreLayers hK hl hgl
  omega

/-- Exact classical semantics of `slotRestrictPreLayers` on a clean ancilla bank: computes the
masked query bits, masked phase bit, and kickback bit according to whether `s.1` matches an entry
in `πm`. -/
lemma classicalRun_slotRestrictPreLayers {totalW m : ℕ} {πm : List (List Bool × Bool)}
    {s : OracleSlot} {base : ℕ}
    (hK : 1 ≤ πm.length)
    (hπm_len : ∀ p ∈ πm, p.1.length ≤ m)
    (hπm_nd : (πm.map Prod.fst).Nodup)
    (hslen : s.1.length = m + 1) (hsnd : (s.2 :: s.1).Nodup)
    (hslt : ∀ q ∈ s.2 :: s.1, q < base)
    (hbase : base + restrictSlotStride m πm.length ≤ totalW)
    {x : Fin totalW → Bool}
    (hclean : ∀ q, base ≤ q → q < base + restrictSlotStride m πm.length → readBit x q = false) :
    let xF := GateCode.classicalRun (slotRestrictPreLayers m πm s base).flatten x
    let u := lsbValue (s.1.map (readBit x))
    let hitOpt := πm.find? fun p ↦ decide (encodeQueryNat p.1 = u)
    (∀ b < m + 1,
      readBit xF (base + restrictOffQsMask m πm.length + b) =
        (readBit x (s.1.getD b 0) && !hitOpt.isSome)) ∧
    readBit xF (base + restrictOffQsMask m πm.length + (m + 1)) =
      (readBit x s.2 && !hitOpt.isSome) ∧
    readBit xF (base + restrictOffKick m πm.length) =
      (readBit x s.2 && (hitOpt.map Prod.snd).getD false) := by
  intro xF u hitOpt
  have hcl_all := isClassical_slotRestrictPreLayers hK hslen hsnd hslt hbase
  -- Unpack geometry
  set K := πm.length
  set Lk := Nat.clog 2 K
  set capK := 2 * K + 2
  set Pk := cappedPow2 capK Lk
  set Lm := Nat.clog 2 (m + 1)
  set capM := 2 * (m + 1) + 2
  set Pm := cappedPow2 capM Lm
  set Lm2 := Nat.clog 2 (m + 2)
  set capM2 := 2 * (m + 2) + 2
  set Pm2 := cappedPow2 capM2 Lm2
  have hcapK : 2 ^ Lk ≤ capK := two_pow_clog_le_two_mul_add_two K
  have hcapM : 2 ^ Lm ≤ capM := two_pow_clog_le_two_mul_add_two (m + 1)
  have hcapM2 : 2 ^ Lm2 ≤ capM2 := two_pow_clog_le_two_mul_add_two (m + 2)
  have hPk : Pk = 2 ^ Lk := by dsimp only [Pk]; rw [cappedPow2_eq, min_eq_right hcapK]
  have hPm : Pm = 2 ^ Lm := by dsimp only [Pm]; rw [cappedPow2_eq, min_eq_right hcapM]
  have hPm2 : Pm2 = 2 ^ Lm2 := by dsimp only [Pm2]; rw [cappedPow2_eq, min_eq_right hcapM2]
  have hKPk : K ≤ Pk := by rw [hPk]; exact Nat.le_pow_clog one_lt_two K
  have hmPm : m + 1 ≤ Pm := by rw [hPm]; exact Nat.le_pow_clog one_lt_two (m + 1)
  have hm2Pm2 : m + 2 ≤ Pm2 := by rw [hPm2]; exact Nat.le_pow_clog one_lt_two (m + 2)
  have hPk1 : 1 ≤ Pk := by omega
  have hPm1 : 1 ≤ Pm := by omega
  have hPm21 : 1 ≤ Pm2 := by omega
  set offEq := (m + 1) * Pk
  set offAnd := offEq + K * Pm
  set andSz := max Lm 1 * Pm
  set offHitIn := offAnd + K * andSz
  set offValIn := offHitIn + Pk
  set offXorHit := offValIn + Pk
  set xorSz := max Lk 1 * Pk
  set offXorVal := offXorHit + xorSz
  set xorD := if Lk = 0 then 1 else 2 * Lk
  set notHitW := base + offXorVal + xorSz
  set maskFanBase := notHitW + 1
  set qsMaskBase := maskFanBase + Pm2
  set kickW := qsMaskBase + (m + 2)
  have hstr_eq : restrictSlotStride m K =
      (m + 1) * Pk + K * Pm + K * andSz + Pk + Pk + xorSz + xorSz + 1 + Pm2 + (m + 2) + 1 := rfl
  have hoffQs_eq : base + restrictOffQsMask m K = qsMaskBase := by
    simp only [restrictOffQsMask_eq, qsMaskBase, maskFanBase, notHitW, offXorVal, offXorHit,
      offValIn,
      offHitIn, offAnd, offEq, andSz, xorSz, Pk, Pm, Pm2, Lk, Lm, Lm2, capK, capM, capM2]
    omega
  have hoffKick_eq : base + restrictOffKick m K = kickW := by
    simp only [restrictOffKick_eq, kickW]
    omega
  change base + restrictSlotStride m K ≤ totalW at hbase
  rw [hstr_eq] at hbase
  have hclean' : ∀ q, base ≤ q →
      q < base + ((m + 1) * Pk + K * Pm + K * andSz + Pk + Pk + xorSz + xorSz + 1 + Pm2 +
        (m + 2) + 1) → readBit x q = false := fun q h1 h2 ↦
      hclean q h1 (by rw [← hstr_eq] at h2; exact h2)
  have hqs_lt : ∀ b < m + 1, s.1.getD b 0 < base := fun b hb ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hslt _ (List.mem_cons_of_mem _ (List.getElem_mem _))
  have hph_lt : s.2 < base := hslt _ (List.mem_cons_self ..)
  have hqs_inj : ∀ b₁ < m + 1, ∀ b₂ < m + 1, s.1.getD b₁ 0 = s.1.getD b₂ 0 → b₁ = b₂ := by
    intro b₁ hb₁ b₂ hb₂ heq
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at heq
    exact (List.Nodup.getElem_inj_iff (List.nodup_cons.mp hsnd).2).mp heq
  -- Name the 11 stage code lists
  let fanQs := transposeBlocks (Lk + 1)
    ((List.range (m + 1)).map fun b ↦ fanOutTreeLayers capK (s.1.getD b 0) (base + b * Pk) Lk)
  let eqCopy : List GateCode :=
    (List.range (K * (m + 1))).map fun idx ↦
      (false, base + offEq + (idx / (m + 1)) * Pm + (idx % (m + 1)),
        [base + (idx % (m + 1)) * Pk + (idx / (m + 1))])
  let eqFlip : List GateCode :=
    ((List.range (K * Pm)).filter fun idx ↦
      let k := idx / Pm
      let b := idx % Pm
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
  -- Split `xF` step by step through the 11 stages
  set x1 := GateCode.classicalRun fanQs.flatten x
  set x2 := GateCode.classicalRun eqCopy x1
  set x3 := GateCode.classicalRun eqFlip x2
  set x4 := GateCode.classicalRun andStage.flatten x3
  set x5 := GateCode.classicalRun hitCopy x4
  set x6 := GateCode.classicalRun valCopy x5
  set x7 := GateCode.classicalRun xorStage.flatten x6
  set x8 := GateCode.classicalRun notHitLs.flatten x7
  set x9 := GateCode.classicalRun maskFan.flatten x8
  set x10 := GateCode.classicalRun maskSlot x9
  have hxF_eq : xF = GateCode.classicalRun kickL x10 := by
    dsimp only [xF, x10, x9, x8, x7, x6, x5, x4, x3, x2, x1]
    change GateCode.classicalRun
      (fanQs ++ [eqCopy, eqFlip] ++ andStage ++ [hitCopy, valCopy] ++ xorStage ++
        notHitLs ++ maskFan ++ [maskSlot, kickL]).flatten x = _
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      GateCode.classicalRun_append]
  -- Helper: wires `< base` are preserved through every stage
  have hkeep_lt : ∀ (gs : List (List GateCode)),
      (∀ l ∈ gs, l ∈ slotRestrictPreLayers m πm s base) →
      ∀ (y : Fin totalW → Bool) (q : ℕ), q < base →
        readBit (GateCode.classicalRun gs.flatten y) q = readBit y q := by
    intro gs hgs y q hq
    refine readBit_classicalRun_eq_of_forall_target_ne (fun g hg ↦ ?_) y
    obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hg
    have ht := target_mem_slotRestrictPreLayers hK (hgs l hl) hgl
    omega
  -- Stage 1: `x1`
  have hx1_eq : ∀ q, readBit x1 q =
      if base ≤ q ∧ q < base + offEq then
        readBit x (s.1.getD ((q - base) / Pk) 0)
      else readBit x q := by
    have htr1 : x1 = GateCode.classicalRun
        (((List.range (m + 1)).map fun b ↦
          fanOutTreeLayers capK (s.1.getD b 0) (base + b * Pk) Lk).flatMap List.flatten) x := by
      refine classicalRun_transposeBlocks ?_ ?_ ?_ ?_ x
      · intro B hB; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hB; exact length_fanOutTreeLayers ..
      · intro B hB l hl
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
        have hb' := List.mem_range.mp hb
        have h1 : (b + 1) * Pk ≤ (m + 1) * Pk := Nat.mul_le_mul_right _ hb'
        rw [Nat.add_mul, one_mul] at h1
        exact (isClassical_fanOutTreeLayers (m := totalW) hcapK (by have := hqs_lt b hb'; omega)
          (by rw [← hPk]; omega) (Or.inl (by have := hqs_lt b hb'; omega))).1 l hl
      · intro B hB l hl g hg
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
        have hb' := List.mem_range.mp hb
        have h1 : (b + 1) * Pk ≤ (m + 1) * Pk := Nat.mul_le_mul_right _ hb'
        rw [Nat.add_mul, one_mul] at h1
        exact (isClassical_fanOutTreeLayers (m := totalW) hcapK (by have := hqs_lt b hb'; omega)
          (by rw [← hPk]; omega) (Or.inl (by have := hqs_lt b hb'; omega))).2 l hl g hg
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
    rw [htr1]
    have hind : ∀ r ≤ m + 1, ∀ q,
        readBit (GateCode.classicalRun
          (((List.range r).map fun b ↦
            fanOutTreeLayers capK (s.1.getD b 0) (base + b * Pk) Lk).flatMap List.flatten) x) q =
          if base ≤ q ∧ q < base + r * Pk then readBit x (s.1.getD ((q - base) / Pk) 0)
          else readBit x q := by
      intro r
      induction r with
      | zero => intro _ q; simp
      | succ r ih =>
        intro hr q
        rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
          List.flatMap_singleton, GateCode.classicalRun_append]
        have h1 : (r + 1) * Pk ≤ (m + 1) * Pk := Nat.mul_le_mul_right _ hr
        rw [Nat.add_mul, one_mul] at h1
        have hrb := readBit_classicalRun_fanOutTreeLayers (m := totalW)
          (src := s.1.getD r 0) (dstBase := base + r * Pk) hcapK
          (by rw [← hPk]; omega) (Or.inl (by have := hqs_lt r (by omega); omega))
          (fun j hj ↦ by
            rw [ih (by omega), ite_eq_right (by rw [← hPk] at hj; omega)]
            exact hclean' _ (by omega) (by rw [← hPk] at hj; omega)) q
        rw [hrb, ← hPk]
        by_cases hin : base + r * Pk ≤ q ∧ q < base + r * Pk + Pk
        · rw [ite_eq_left hin,
            ite_eq_left (by rw [Nat.add_mul, one_mul]; omega : base ≤ q ∧ q < base + (r + 1) * Pk)]
          have hsrc : readBit (GateCode.classicalRun
              (((List.range r).map fun b ↦
                fanOutTreeLayers capK (s.1.getD b 0) (base + b * Pk) Lk).flatMap List.flatten) x)
              (s.1.getD r 0) = readBit x (s.1.getD r 0) := by
            rw [ih (by omega), ite_eq_right (by have := hqs_lt r (by omega); omega)]
          have hdiv : (q - base) / Pk = r := by
            have hqeq : q - base = (q - base - r * Pk) + r * Pk := by omega
            rw [hqeq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          rw [hsrc, hdiv]
        · rw [ite_eq_right hin, ih (by omega)]
          have hiff : (base ≤ q ∧ q < base + r * Pk) ↔ (base ≤ q ∧ q < base + (r + 1) * Pk) := by
            rw [Nat.add_mul, one_mul]; omega
          simp only [hiff]
    exact hind (m + 1) le_rfl
  -- Stage 2: `x2` (copies `x1` into `eqCopy` targets)
  have hx2_eq : ∀ q, readBit x2 q =
      if base + offEq ≤ q ∧ q < base + offAnd ∧ (q - (base + offEq)) % Pm < m + 1 then
        readBit x (s.1.getD ((q - (base + offEq)) % Pm) 0)
      else readBit x1 q := by
    intro q
    dsimp only [x2, eqCopy]
    have hcl2 := readBit_classicalRun_cnot_range (m := totalW) (n := K * (m + 1))
      (dst := fun idx ↦ base + offEq + (idx / (m + 1)) * Pm + (idx % (m + 1)))
      (src := fun idx ↦ base + (idx % (m + 1)) * Pk + (idx / (m + 1)))
      (fun idx hidx ↦ by
        have hq' : idx / (m + 1) < K := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hr' : idx % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
        have h1 : (idx / (m + 1) + 1) * Pm ≤ K * Pm := Nat.mul_le_mul_right _ hq'
        rw [Nat.add_mul, one_mul] at h1; omega)
      (fun i hi j hj heq ↦ by
        have hr1 : i % (m + 1) < Pm := lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos m)) hmPm
        have hr2 : j % (m + 1) < Pm := lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos m)) hmPm
        have hd : 0 < Pm := by omega
        have heq' : i % (m + 1) + i / (m + 1) * Pm = j % (m + 1) + j / (m + 1) * Pm := by omega
        have hm_eq : i % (m + 1) = j % (m + 1) := by
          have := congrArg (· % Pm) heq'
          rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at this
        have hq_eq : i / (m + 1) = j / (m + 1) := by
          have := congrArg (· / Pm) heq'
          rwa [Nat.add_mul_div_right _ _ hd, Nat.add_mul_div_right _ _ hd,
            Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2, zero_add, zero_add] at this
        rw [← Nat.div_add_mod i (m + 1), ← Nat.div_add_mod j (m + 1), hq_eq, hm_eq])
      (fun i _ j hj ↦ by
        have hq' : j / (m + 1) < K := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hr' : j % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
        have h1 : (j % (m + 1) + 1) * Pk ≤ (m + 1) * Pk := Nat.mul_le_mul_right _ hr'
        rw [Nat.add_mul, one_mul] at h1; omega)
      x1 q
    rw [hcl2]
    by_cases hin : base + offEq ≤ q ∧ q < base + offAnd ∧ (q - (base + offEq)) % Pm < m + 1
    · rw [ite_eq_left hin]
      set k := (q - (base + offEq)) / Pm
      set b := (q - (base + offEq)) % Pm
      have hk_lt : k < K := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      have hb_lt : b < m + 1 := hin.2.2
      set idx₀ := k * (m + 1) + b
      have hidx₀_lt : idx₀ < K * (m + 1) := by
        have h1 : (k + 1) * (m + 1) ≤ K * (m + 1) := Nat.mul_le_mul_right _ hk_lt
        rw [Nat.add_mul, one_mul] at h1; omega
      have hidx₀_div : idx₀ / (m + 1) = k := by
        rw [show idx₀ = b + k * (m + 1) by omega, Nat.add_mul_div_right _ _ (Nat.succ_pos m),
          Nat.div_eq_of_lt hb_lt, zero_add]
      have hidx₀_mod : idx₀ % (m + 1) = b := by
        rw [show idx₀ = b + k * (m + 1) by omega, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hb_lt]
      have hdst₀ : base + offEq + (idx₀ / (m + 1)) * Pm + (idx₀ % (m + 1)) = q := by
        rw [hidx₀_div, hidx₀_mod]
        have hdm := Nat.div_add_mod (q - (base + offEq)) Pm
        rw [mul_comm] at hdm
        change k * Pm + b = q - (base + offEq) at hdm
        omega
      cases hfind : (List.range (K * (m + 1))).find?
          (fun idx ↦ base + offEq + (idx / (m + 1)) * Pm + (idx % (m + 1)) == q) with
      | none =>
        exfalso
        have := List.find?_eq_none.mp hfind idx₀ (List.mem_range.mpr hidx₀_lt)
        simp [hdst₀] at this
      | some idx =>
        have hsat := List.find?_some hfind
        simp only [beq_iff_eq] at hsat
        have hidx_lt := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hb_idx : idx % (m + 1) = b := by
          have hr1 : idx % (m + 1) < Pm := lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos m)) hmPm
          have := congrArg (· % Pm) (by omega :
            idx % (m + 1) + idx / (m + 1) * Pm = q - (base + offEq))
          rwa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1] at this
        have hk_idx : idx / (m + 1) = k := by
          have hr1 : idx % (m + 1) < Pm := lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos m)) hmPm
          have := congrArg (· / Pm) (by omega :
            idx % (m + 1) + idx / (m + 1) * Pm = q - (base + offEq))
          rwa [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr1, zero_add] at this
        have hclean_q : readBit x1 q = false := by
          rw [hx1_eq, ite_eq_right (by omega)]; exact hclean' q (by omega) (by omega)
        have hsrc_eq : readBit x1 (base + (idx % (m + 1)) * Pk + idx / (m + 1)) =
            readBit x (s.1.getD b 0) := by
          rw [hb_idx, hk_idx, hx1_eq]
          have h1 : (b + 1) * Pk ≤ (m + 1) * Pk := Nat.mul_le_mul_right _ hb_lt
          rw [Nat.add_mul, one_mul] at h1
          have hkp : k < Pk := lt_of_lt_of_le hk_lt hKPk
          have hlt : base + b * Pk + k < base + offEq := by
            dsimp only [offEq]
            calc base + b * Pk + k < base + (b * Pk + Pk) := by omega
              _ ≤ base + (m + 1) * Pk := Nat.add_le_add_left h1 base
          rw [ite_eq_left ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), hlt⟩]
          have hdiv : (base + b * Pk + k - base) / Pk = b := by
            rw [add_assoc, Nat.add_sub_cancel_left, add_comm (b * Pk) k,
              Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hkp, zero_add]
          rw [hdiv]
        dsimp only
        rw [hclean_q, hsrc_eq, Bool.false_xor]
    · rw [ite_eq_right hin]
      have hnone : ((List.range (K * (m + 1))).find?
          fun idx ↦ base + offEq + (idx / (m + 1)) * Pm + (idx % (m + 1)) == q) = none := by
        rw [List.find?_eq_none]
        intro idx hidx
        have hidx' := List.mem_range.mp hidx
        have hq' : idx / (m + 1) < K := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hr' : idx % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
        have h1 : (idx / (m + 1) + 1) * Pm ≤ K * Pm := Nat.mul_le_mul_right _ hq'
        rw [Nat.add_mul, one_mul] at h1
        simp only [beq_iff_eq]
        intro heq
        apply hin
        refine ⟨by omega, by omega, ?_⟩
        have hmod : (q - (base + offEq)) % Pm = idx % (m + 1) := by
          rw [show q - (base + offEq) = idx % (m + 1) + idx / (m + 1) * Pm by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le hr' hmPm)]
        omega
      rw [hnone]
  -- Stage 3: `x3` (flips bits to form equality checks)
  have hx3_eq : ∀ q, readBit x3 q =
      if base + offEq ≤ q ∧ q < base + offAnd then
        let k := (q - (base + offEq)) / Pm
        let b := (q - (base + offEq)) % Pm
        if b < m + 1 then
          decide (readBit x (s.1.getD b 0) =
            (queryBitsOfWord m (πm.getD k ([], false)).1).getD b false)
        else true
      else readBit x1 q := by
    intro q
    dsimp only [x3, eqFlip]
    rw [readBit_classicalRun_not_list (List.nodup_range.filter _)
      (fun idx hidx ↦ by have := List.mem_range.mp (List.mem_filter.mp hidx).1; omega)
      (fun _ _ _ _ h ↦ by omega)]
    by_cases hin : base + offEq ≤ q ∧ q < base + offAnd
    · rw [ite_eq_left hin]
      set k := (q - (base + offEq)) / Pm
      set b := (q - (base + offEq)) % Pm
      have hex_iff : (∃ idx ∈ (List.range (K * Pm)).filter (fun idx ↦
          if idx % Pm < m + 1 then
            !(queryBitsOfWord m (πm.getD (idx / Pm) ([], false)).1).getD (idx % Pm) false
          else true), base + offEq + idx = q) ↔
          ((if b < m + 1 then
            !(queryBitsOfWord m (πm.getD k ([], false)).1).getD b false else true) = true) := by
        constructor
        · rintro ⟨idx, hidx, heq⟩
          have hpred := (List.mem_filter.mp hidx).2
          have hidx_eq : idx = q - (base + offEq) := by omega
          subst hidx_eq; exact hpred
        · intro hpred
          refine ⟨q - (base + offEq), List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hpred⟩,
            by omega⟩
      by_cases hb : b < m + 1
      · have hx2q : readBit x2 q = readBit x (s.1.getD b 0) := by
          rw [hx2_eq, ite_eq_left ⟨hin.1, hin.2, hb⟩]
        rw [ite_eq_left hb]
        simp only [hex_iff, hb, ↓reduceIte, hx2q]
        cases readBit x (s.1.getD b 0) <;>
          cases (queryBitsOfWord m (πm.getD k ([], false)).1).getD b false <;> decide
      · have hx2q : readBit x2 q = false := by
          rw [hx2_eq, ite_eq_right (by omega), hx1_eq, ite_eq_right (by omega)]
          exact hclean' q (by omega) (by omega)
        rw [ite_eq_right hb]
        simp only [hex_iff, hb, ↓reduceIte, hx2q, Bool.not_false]
    · rw [ite_eq_right hin]
      have hnot : ¬∃ idx ∈ (List.range (K * Pm)).filter (fun idx ↦
          if idx % Pm < m + 1 then
            !(queryBitsOfWord m (πm.getD (idx / Pm) ([], false)).1).getD (idx % Pm) false
          else true), base + offEq + idx = q := by
        rintro ⟨idx, hidx, heq⟩
        have := List.mem_range.mp (List.mem_filter.mp hidx).1; omega
      rw [ite_eq_right hnot, hx2_eq, ite_eq_right (by omega)]
  -- Stage 4: `x4` (AND trees across `k < K`)
  have hx4_out : ∀ k < K,
      readBit x4 (binTreeOutWire (base + offAnd + k * andSz) Pm Lm) =
        decide (encodeQueryNat (πm.getD k ([], false)).1 = u) := by
    have htr4 : x4 = GateCode.classicalRun
        (((List.range K).map fun k ↦
          andTreeLayers capM (base + offEq + k * Pm) (base + offAnd + k * andSz) Lm).flatMap
            List.flatten) x3 := by
      refine classicalRun_transposeBlocks ?_ ?_ ?_ ?_ x3
      · intro B hB; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hB
        simp only [andTreeLayers_eq]; split_ifs with h0 <;> simp <;> omega
      · intro B hB l hl
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hB
        have hk' := List.mem_range.mp hk
        have h1 : (k + 1) * Pm ≤ K * Pm := Nat.mul_le_mul_right _ hk'
        have h2 : (k + 1) * andSz ≤ K * andSz := Nat.mul_le_mul_right _ hk'
        rw [Nat.add_mul, one_mul] at h1 h2
        exact (isClassical_andTreeLayers (m := totalW) hcapM (by rw [← hPm]; omega)
          (by rw [← hPm]; omega) (Or.inl (by rw [← hPm]; omega))).1 l hl
      · intro B hB l hl g hg
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hB
        have hk' := List.mem_range.mp hk
        have h1 : (k + 1) * Pm ≤ K * Pm := Nat.mul_le_mul_right _ hk'
        have h2 : (k + 1) * andSz ≤ K * andSz := Nat.mul_le_mul_right _ hk'
        rw [Nat.add_mul, one_mul] at h1 h2
        exact (isClassical_andTreeLayers (m := totalW) hcapM (by rw [← hPm]; omega)
          (by rw [← hPm]; omega) (Or.inl (by rw [← hPm]; omega))).2 l hl g hg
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
    have hind : ∀ r ≤ K,
        (∀ k < r, readBit (GateCode.classicalRun
            (((List.range r).map fun k ↦
              andTreeLayers capM (base + offEq + k * Pm) (base + offAnd + k * andSz) Lm).flatMap
                List.flatten) x3)
            (binTreeOutWire (base + offAnd + k * andSz) Pm Lm) =
          decide (encodeQueryNat (πm.getD k ([], false)).1 = u)) ∧
        (∀ q, (q < base + offAnd ∨ base + offAnd + r * andSz ≤ q) →
          readBit (GateCode.classicalRun
            (((List.range r).map fun k ↦
              andTreeLayers capM (base + offEq + k * Pm) (base + offAnd + k * andSz) Lm).flatMap
                List.flatten) x3) q = readBit x3 q) := by
      intro r
      induction r with
      | zero => intro _; exact ⟨fun k hk ↦ by omega, fun q _ ↦ rfl⟩
      | succ r ih =>
        intro hr
        obtain ⟨ih_out, ih_fix⟩ := ih (by omega)
        have h1 : (r + 1) * Pm ≤ K * Pm := Nat.mul_le_mul_right _ hr
        have h2 : (r + 1) * andSz ≤ K * andSz := Nat.mul_le_mul_right _ hr
        rw [Nat.add_mul, one_mul] at h1 h2
        have hstep := readBit_classicalRun_andTreeLayers (m := totalW) hcapM
          (inBase := base + offEq + r * Pm) (ancBase := base + offAnd + r * andSz)
          (by rw [← hPm]; omega) (Or.inl (by rw [← hPm]; omega))
          (x := GateCode.classicalRun
            (((List.range r).map fun k ↦
              andTreeLayers capM (base + offEq + k * Pm) (base + offAnd + k * andSz) Lm).flatMap
                List.flatten) x3)
          (fun q hq1 hq2 ↦ by
            rw [ih_fix q (Or.inr hq1), hx3_eq, ite_eq_right (by omega), hx1_eq,
              ite_eq_right (by omega)]
            exact hclean' q (by omega) (by rw [← hPm] at hq2; omega))
        constructor
        · intro k hk
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
            List.flatMap_singleton, GateCode.classicalRun_append]
          by_cases hkr : k = r
          · subst hkr
            rw [hstep.1]
            have hall_iff : ((List.range (2 ^ Lm)).all fun b ↦
                readBit (GateCode.classicalRun
                  (((List.range k).map fun j ↦
                    andTreeLayers capM (base + offEq + j * Pm) (base + offAnd + j * andSz)
                      Lm).flatMap List.flatten) x3)
                  (base + offEq + k * Pm + b)) =
                decide (encodeQueryNat (πm.getD k ([], false)).1 = u) := by
              rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
              have hk_mem : πm.getD k ([], false) ∈ πm := by
                rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
              have hlen_k : (πm.getD k ([], false)).1.length ≤ m := hπm_len _ hk_mem
              have hbs_len : (s.1.map (readBit x)).length = m + 1 := by simp [hslen]
              have hiff := queryBitsOfWord_eq_iff_encode (m := m) (bs := s.1.map (readBit x))
                (w := (πm.getD k ([], false)).1) hbs_len hlen_k
              rw [eq_comm, ← hiff]
              constructor
              · intro hall b hb
                have hbm : b ∈ List.range (2 ^ Lm) := List.mem_range.mpr (by rw [← hPm]; omega)
                have hbb := hall b hbm
                rw [ih_fix _ (Or.inl (by omega)), hx3_eq, ite_eq_left (by omega)] at hbb
                have hdiv : (base + offEq + k * Pm + b - (base + offEq)) / Pm = k := by
                  rw [show base + offEq + k * Pm + b - (base + offEq) = b + k * Pm by omega,
                    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
                have hmod : (base + offEq + k * Pm + b - (base + offEq)) % Pm = b := by
                  rw [show base + offEq + k * Pm + b - (base + offEq) = b + k * Pm by omega,
                    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                simp only [hdiv, hmod, hb, ↓reduceIte, decide_eq_true_eq] at hbb
                rw [List.getD_eq_getElem _ _ (by simp [hslen]; omega), List.getElem_map,
                  ← List.getD_eq_getElem _ 0 (by omega)]
                exact hbb
              · intro hall b hb
                have hb' : b < Pm := by rw [hPm]; exact List.mem_range.mp hb
                rw [ih_fix _ (Or.inl (by omega)), hx3_eq, ite_eq_left (by omega)]
                have hdiv : (base + offEq + k * Pm + b - (base + offEq)) / Pm = k := by
                  rw [show base + offEq + k * Pm + b - (base + offEq) = b + k * Pm by omega,
                    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb', zero_add]
                have hmod : (base + offEq + k * Pm + b - (base + offEq)) % Pm = b := by
                  rw [show base + offEq + k * Pm + b - (base + offEq) = b + k * Pm by omega,
                    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb']
                simp only [hdiv, hmod]
                split_ifs with hbm
                · rw [decide_eq_true_eq]
                  have := hall b hbm
                  rwa [List.getD_eq_getElem _ _ (by simp [hslen]; omega), List.getElem_map,
                    ← List.getD_eq_getElem _ 0 (by omega)] at this
                · rfl
            exact hall_iff
          · have hbw := binTreeOutWire_bounds (base + offAnd + k * andSz) Pm Lm hPm1
            have hmul : (k + 1) * andSz ≤ r * andSz := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at hmul
            rw [hstep.2 _ (Or.inl (by omega)), ih_out k (by omega)]
        · intro q hq
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
            List.flatMap_singleton, GateCode.classicalRun_append]
          rw [Nat.add_mul, one_mul] at hq
          rw [hstep.2 q (by rw [← hPm]; omega), ih_fix q (by omega)]
    rw [htr4]
    exact (hind K le_rfl).1
  have hx4_outside : ∀ q, (q < base + offAnd ∨ base + offHitIn ≤ q) →
      readBit x4 q = readBit x3 q := fun q hq ↦ by
    refine readBit_classicalRun_eq_of_forall_target_ne (fun g hg ↦ ?_) x3
    obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hg
    obtain ⟨B, hB, l', hl', hgl'⟩ := mem_gateCodeWires_of_mem_transposeBlocks hl hgl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hB
    have hk' := List.mem_range.mp hk
    have ht := target_mem_andTreeLayers hcapM hl' hgl'
    have hmul : (k + 1) * andSz ≤ K * andSz := Nat.mul_le_mul_right _ hk'
    rw [Nat.add_mul, one_mul] at hmul
    rw [← hPm] at ht; omega
  -- Helper: injectivity of `binTreeOutWire` across `k < K`
  have hhit_lt : ∀ k < K, binTreeOutWire (base + offAnd + k * andSz) Pm Lm < base + offHitIn := by
    intro k hk
    have h1 := binTreeOutWire_bounds (base + offAnd + k * andSz) Pm Lm hPm1
    have hmul : (k + 1) * andSz ≤ K * andSz := Nat.mul_le_mul_right _ hk
    rw [Nat.add_mul, one_mul] at hmul; omega
  -- Stage 5 & 6: `x5` (`hitCopy`) and `x6` (`valCopy`)
  have hx5_eq : ∀ q, readBit x5 q =
      if base + offHitIn ≤ q ∧ q < base + offHitIn + K then
        decide (encodeQueryNat (πm.getD (q - (base + offHitIn)) ([], false)).1 = u)
      else readBit x4 q := by
    intro q
    dsimp only [x5, hitCopy]
    rw [readBit_classicalRun_cnot_range (m := totalW) (n := K)
      (fun k hk ↦ by omega) (fun _ _ _ _ h ↦ by omega)
      (fun i _ j hj ↦ by have := hhit_lt j hj; omega)]
    by_cases hin : base + offHitIn ≤ q ∧ q < base + offHitIn + K
    · rw [ite_eq_left hin]
      set k := q - (base + offHitIn)
      have hfind : ((List.range K).find? fun j ↦ base + offHitIn + j == q) = some k := by
        cases hf : (List.range K).find? fun j ↦ base + offHitIn + j == q with
        | none =>
          exfalso; have := List.find?_eq_none.mp hf k (List.mem_range.mpr (by omega))
          simp [k] at this; omega
        | some j =>
          have hsat := List.find?_some hf; simp only [beq_iff_eq] at hsat
          congr 1; omega
      rw [hfind]; dsimp only
      rw [hx4_out k (by omega), hx4_outside q (Or.inr (by omega)), hx3_eq,
        ite_eq_right (by omega), hx1_eq, ite_eq_right (by omega), hclean' q (by omega) (by omega),
        Bool.false_xor]
    · rw [ite_eq_right hin]
      have hnone : ((List.range K).find? fun j ↦ base + offHitIn + j == q) = none := by
        rw [List.find?_eq_none]; intro j hj; have := List.mem_range.mp hj
        simp only [beq_iff_eq]; omega
      rw [hnone]
  have hx6_eq : ∀ q, readBit x6 q =
      if base + offValIn ≤ q ∧ q < base + offValIn + K then
        (πm.getD (q - (base + offValIn)) ([], false)).2 &&
          decide (encodeQueryNat (πm.getD (q - (base + offValIn)) ([], false)).1 = u)
      else readBit x5 q := by
    intro q
    dsimp only [x6, valCopy]
    rw [readBit_classicalRun_cnot_list (List.nodup_range.filter _)
      (fun k hk ↦ by have := List.mem_range.mp (List.mem_filter.mp hk).1; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun i _ j hj ↦ by have := hhit_lt j (List.mem_range.mp (List.mem_filter.mp hj).1); omega)]
    by_cases hin : base + offValIn ≤ q ∧ q < base + offValIn + K
    · rw [ite_eq_left hin]
      set k := q - (base + offValIn)
      have hclean_q : readBit x5 q = false := by
        rw [hx5_eq, ite_eq_right (by omega), hx4_outside q (Or.inr (by omega)), hx3_eq,
          ite_eq_right (by omega), hx1_eq, ite_eq_right (by omega)]
        exact hclean' q (by omega) (by omega)
      cases hv : (πm.getD k ([], false)).2 with
      | false =>
        simp only [Bool.false_and]
        have hnone : (((List.range K).filter fun j ↦ (πm.getD j ([], false)).2).find?
            fun j ↦ base + offValIn + j == q) = none := by
          rw [List.find?_eq_none]; intro j hj
          have hjf := List.mem_filter.mp hj
          simp only [beq_iff_eq]
          intro heq
          have hjk : j = k := by omega
          subst hjk; rw [hv] at hjf; simp at hjf
        rw [hnone, hclean_q]
      | true =>
        simp only [Bool.true_and]
        have hfind : (((List.range K).filter fun j ↦ (πm.getD j ([], false)).2).find?
            fun j ↦ base + offValIn + j == q) = some k := by
          cases hf : ((List.range K).filter fun j ↦ (πm.getD j ([], false)).2).find?
              fun j ↦ base + offValIn + j == q with
          | none =>
            exfalso
            have hk_mem : k ∈ (List.range K).filter fun j ↦ (πm.getD j ([], false)).2 :=
              List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hv⟩
            have := List.find?_eq_none.mp hf k hk_mem
            simp [k] at this; omega
          | some j =>
            have hsat := List.find?_some hf; simp only [beq_iff_eq] at hsat; congr 1; omega
        rw [hfind]; dsimp only
        rw [hclean_q, Bool.false_xor, hx5_eq,
          ite_eq_right (by have := hhit_lt k (by omega); omega), hx4_out k (by omega)]
    · rw [ite_eq_right hin]
      have hnone : (((List.range K).filter fun j ↦ (πm.getD j ([], false)).2).find?
          fun j ↦ base + offValIn + j == q) = none := by
        rw [List.find?_eq_none]; intro j hj
        have := List.mem_range.mp (List.mem_filter.mp hj).1
        simp only [beq_iff_eq]; omega
      rw [hnone]
  -- Uniqueness of matching index in `πm`
  have hmatch_uniq : ∀ i < K, ∀ j < K,
      encodeQueryNat (πm.getD i ([], false)).1 = u →
      encodeQueryNat (πm.getD j ([], false)).1 = u → i = j := by
    intro i hi j hj hei hej
    have heq_w : (πm.getD i ([], false)).1 = (πm.getD j ([], false)).1 := by
      have h1 := congrArg decodeQueryNat (hei.trans hej.symm)
      rw [decodeQueryNat_encodeQueryNat, decodeQueryNat_encodeQueryNat] at h1
      exact Option.some.inj h1
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at heq_w
    have hmap_eq : (πm.map Prod.fst)[i]'(by simp; omega) =
        (πm.map Prod.fst)[j]'(by simp; omega) := by
      simp [heq_w]
    exact (List.Nodup.getElem_inj_iff hπm_nd).mp hmap_eq
  -- Stage 7: `x7` (`xorStage`)
  have htr7 : x7 = GateCode.classicalRun
      ((xorTreeLayers capK (base + offHitIn) (base + offXorHit) Lk).flatten ++
        (xorTreeLayers capK (base + offValIn) (base + offXorVal) Lk).flatten) x6 := by
    have h := classicalRun_transposeBlocks (m := totalW) (D := xorD)
      (blocks := [ xorTreeLayers capK (base + offHitIn) (base + offXorHit) Lk,
        xorTreeLayers capK (base + offValIn) (base + offXorVal) Lk ])
      (fun B hB ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl <;> (
          simp only [xorTreeLayers_eq]
          split_ifs with h0
          · simp [xorD, h0]
          · simp only [xorD, h0, ↓reduceIte, List.length_flatMap, List.length_cons,
              List.length_nil, List.map_const', List.sum_replicate, List.length_range,
              smul_eq_mul]
            omega))
      (fun B hB l hl ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl
        · exact (isClassical_xorTreeLayers (m := totalW) hcapK (by rw [← hPk]; omega)
            (by rw [← hPk]; omega) (Or.inl (by rw [← hPk]; omega))).1 l hl
        · exact (isClassical_xorTreeLayers (m := totalW) hcapK (by rw [← hPk]; omega)
            (by rw [← hPk]; omega) (Or.inl (by rw [← hPk]; omega))).1 l hl)
      (fun B hB l hl g hg ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl
        · exact (isClassical_xorTreeLayers (m := totalW) hcapK (by rw [← hPk]; omega)
            (by rw [← hPk]; omega) (Or.inl (by rw [← hPk]; omega))).2 l hl g hg
        · exact (isClassical_xorTreeLayers (m := totalW) hcapK (by rw [← hPk]; omega)
            (by rw [← hPk]; omega) (Or.inl (by rw [← hPk]; omega))).2 l hl g hg)
      (by
        refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
        simp only [List.mem_singleton, forall_eq]
        intro l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
        have h1 := mem_gateCodeWires_xorTreeLayers hcapK hl₁ hg₁ hw₁
        have h2 := mem_gateCodeWires_xorTreeLayers hcapK hl₂ hg₂ hw₂
        rw [← hPk] at h1 h2; omega) x6
    simpa [List.flatMap_cons, List.flatMap_nil] using h
  have hxor1 := readBit_classicalRun_xorTreeLayers (m := totalW) hcapK
    (inBase := base + offHitIn) (ancBase := base + offXorHit)
    (by rw [← hPk]; omega) (Or.inl (by rw [← hPk]; omega)) (x := x6)
    (fun q hq1 hq2 ↦ by
      rw [hx6_eq, ite_eq_right (by omega), hx5_eq, ite_eq_right (by omega),
        hx4_outside q (Or.inr (by omega)), hx3_eq, ite_eq_right (by omega), hx1_eq,
        ite_eq_right (by omega)]
      exact hclean' q (by omega) (by rw [← hPk] at hq2; omega))
  have hxor2 := readBit_classicalRun_xorTreeLayers (m := totalW) hcapK
    (inBase := base + offValIn) (ancBase := base + offXorVal)
    (by rw [← hPk]; omega) (Or.inl (by rw [← hPk]; omega))
    (x := GateCode.classicalRun
      (xorTreeLayers capK (base + offHitIn) (base + offXorHit) Lk).flatten x6)
    (fun q hq1 hq2 ↦ by
      rw [hxor1.2 q (Or.inr (by rw [← hPk]; omega)), hx6_eq, ite_eq_right (by omega), hx5_eq,
        ite_eq_right (by omega), hx4_outside q (Or.inr (by omega)), hx3_eq, ite_eq_right (by omega),
        hx1_eq, ite_eq_right (by omega)]
      exact hclean' q (by omega) (by rw [← hPk] at hq2; omega))
  have hany_bounds := binTreeOutWire_bounds (base + offXorHit) Pk Lk hPk1
  have hval_bounds := binTreeOutWire_bounds (base + offXorVal) Pk Lk hPk1
  have hx7_any : readBit x7 anyHitW = hitOpt.isSome := by
    rw [htr7, GateCode.classicalRun_append, hxor2.2 anyHitW (Or.inl (by omega)), hxor1.1]
    have hfn : ∀ j < 2 ^ Lk, readBit x6 (base + offHitIn + j) =
        if j < K then decide (encodeQueryNat (πm.getD j ([], false)).1 = u) else false := by
      intro j hj
      rw [hx6_eq, ite_eq_right (by rw [← hPk] at hj; omega), hx5_eq]
      by_cases hjk : j < K
      · rw [ite_eq_left (by omega), ite_eq_left hjk]
        simp [show base + offHitIn + j - (base + offHitIn) = j by omega]
      · rw [ite_eq_right (by omega), ite_eq_right hjk, hx4_outside _ (Or.inr (by omega)),
          hx3_eq, ite_eq_right (by omega), hx1_eq, ite_eq_right (by omega)]
        exact hclean' _ (by omega) (by rw [← hPk] at hj; omega)
    have hmap : (List.range (2 ^ Lk)).map (fun j ↦ readBit x6 (base + offHitIn + j)) =
        (List.range (2 ^ Lk)).map (fun j ↦
          if j < K then decide (encodeQueryNat (πm.getD j ([], false)).1 = u) else false) :=
      List.map_congr_left fun j hj ↦ hfn j (List.mem_range.mp hj)
    rw [hmap, foldl_xor_eq_any_of_unique]
    · rw [Bool.eq_iff_iff, List.any_eq_true, Option.isSome_iff_exists]
      dsimp only [hitOpt]
      constructor
      · rintro ⟨j, hj, hsat⟩
        split_ifs at hsat with hjk
        rw [decide_eq_true_eq] at hsat
        have hj_mem : πm.getD j ([], false) ∈ πm := by
          rw [List.getD_eq_getElem _ _ hjk]; exact List.getElem_mem _
        cases hf : πm.find? fun p ↦ decide (encodeQueryNat p.1 = u) with
        | some p => exact ⟨p, rfl⟩
        | none =>
          exfalso
          have hfn := List.find?_eq_none.mp hf (πm.getD j ([], false)) hj_mem
          exact hfn (decide_eq_true hsat)
      · rintro ⟨p, hp⟩
        have hpmem : p ∈ πm := List.mem_of_find?_eq_some hp
        have hpsat := List.find?_some hp
        simp only [decide_eq_true_eq] at hpsat
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpmem
        refine ⟨j, List.mem_range.mpr (by rw [← hPk]; omega), ?_⟩
        rw [ite_eq_left hj, List.getD_eq_getElem _ _ hj, decide_eq_true hpsat]
    · intro i hi j hj h1 h2
      split_ifs at h1 h2 with hik hjk
      exact hmatch_uniq i hik j hjk (decide_eq_true_eq.mp h1) (decide_eq_true_eq.mp h2)
  have hx7_val : readBit x7 valOutW = (hitOpt.map Prod.snd).getD false := by
    rw [htr7, GateCode.classicalRun_append, hxor2.1]
    have hfn : ∀ j < 2 ^ Lk,
        readBit (GateCode.classicalRun
          (xorTreeLayers capK (base + offHitIn) (base + offXorHit) Lk).flatten x6)
          (base + offValIn + j) =
        if j < K then
          (πm.getD j ([], false)).2 && decide (encodeQueryNat (πm.getD j ([], false)).1 = u)
        else false := by
      intro j hj
      rw [hxor1.2 _ (Or.inl (by rw [← hPk] at hj; omega)), hx6_eq]
      by_cases hjk : j < K
      · rw [ite_eq_left (by omega), ite_eq_left hjk]
        simp [show base + offValIn + j - (base + offValIn) = j by omega]
      · rw [ite_eq_right (by omega), ite_eq_right hjk, hx5_eq, ite_eq_right (by omega),
          hx4_outside _ (Or.inr (by omega)), hx3_eq, ite_eq_right (by omega), hx1_eq,
          ite_eq_right (by omega)]
        exact hclean' _ (by omega) (by rw [← hPk] at hj; omega)
    have hmap : (List.range (2 ^ Lk)).map (fun j ↦
          readBit (GateCode.classicalRun
            (xorTreeLayers capK (base + offHitIn) (base + offXorHit) Lk).flatten x6)
            (base + offValIn + j)) =
        (List.range (2 ^ Lk)).map (fun j ↦
          if j < K then
            (πm.getD j ([], false)).2 && decide (encodeQueryNat (πm.getD j ([], false)).1 = u)
          else false) :=
      List.map_congr_left fun j hj ↦ hfn j (List.mem_range.mp hj)
    rw [hmap, foldl_xor_eq_any_of_unique]
    · rw [Bool.eq_iff_iff, List.any_eq_true]
      dsimp only [hitOpt]
      constructor
      · rintro ⟨j, hj, hsat⟩
        split_ifs at hsat with hjk
        rw [Bool.and_eq_true, decide_eq_true_eq] at hsat
        have hj_mem : πm.getD j ([], false) ∈ πm := by
          rw [List.getD_eq_getElem _ _ hjk]; exact List.getElem_mem _
        cases hf : πm.find? fun p ↦ decide (encodeQueryNat p.1 = u) with
        | none =>
          exfalso
          have hfn := List.find?_eq_none.mp hf (πm.getD j ([], false)) hj_mem
          exact hfn (decide_eq_true hsat.2)
        | some p =>
          have hpmem := List.mem_of_find?_eq_some hf
          have hpsat := List.find?_some hf
          simp only [decide_eq_true_eq] at hpsat
          obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hpmem
          have hjj : j = j' := hmatch_uniq j hjk j' hj' hsat.2
            (by rw [List.getD_eq_getElem _ _ hj']; exact hpsat)
          subst hjj
          rw [List.getD_eq_getElem _ _ hjk] at hsat
          simp [hsat.1]
      · intro hget
        cases hf : πm.find? fun p ↦ decide (encodeQueryNat p.1 = u) with
        | none => simp [hf] at hget
        | some p =>
          simp only [hf, Option.map_some, Option.getD_some] at hget
          have hpmem := List.mem_of_find?_eq_some hf
          have hpsat := List.find?_some hf
          simp only [decide_eq_true_eq] at hpsat
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpmem
          refine ⟨j, List.mem_range.mpr (by rw [← hPk]; omega), ?_⟩
          rw [ite_eq_left hj, List.getD_eq_getElem _ _ hj, hget, decide_eq_true hpsat]; rfl
    · intro i hi j hj h1 h2
      split_ifs at h1 h2 with hik hjk
      rw [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      exact hmatch_uniq i hik j hjk h1.2 h2.2
  have hx7_clean : ∀ q, notHitW ≤ q →
      q < base + ((m + 1) * Pk + K * Pm + K * andSz + Pk + Pk + xorSz + xorSz + 1 + Pm2 +
        (m + 2) + 1) → readBit x7 q = false := fun q hq1 hq2 ↦ by
    rw [htr7, GateCode.classicalRun_append, hxor2.2 q (Or.inr (by rw [← hPk]; omega)),
      hxor1.2 q (Or.inr (by rw [← hPk]; omega)), hx6_eq, ite_eq_right (by omega), hx5_eq,
      ite_eq_right (by omega), hx4_outside q (Or.inr (by omega)), hx3_eq, ite_eq_right (by omega),
      hx1_eq, ite_eq_right (by omega)]
    exact hclean' q (by omega) hq2
  have hx7_lt : ∀ q < base, readBit x7 q = readBit x q := fun q hq ↦ by
    rw [htr7, GateCode.classicalRun_append, hxor2.2 q (Or.inl (by omega)),
      hxor1.2 q (Or.inl (by omega)), hx6_eq, ite_eq_right (by omega), hx5_eq,
      ite_eq_right (by omega), hx4_outside q (Or.inl (by omega)), hx3_eq, ite_eq_right (by omega),
      hx1_eq, ite_eq_right (by omega)]
  -- Stage 8: `x8` (`notHitLs`)
  have hx8_eq : ∀ q, readBit x8 q =
      if q = notHitW then !hitOpt.isSome else readBit x7 q := by
    intro q
    dsimp only [x8, notHitLs]
    rw [List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.cons_append, List.nil_append, GateCode.classicalRun_cons, GateCode.classicalRun_cons,
      GateCode.classicalRun_nil]
    have hstep1 : readBit (GateCode.classicalStep (false, notHitW, [anyHitW]) x7) notHitW =
        hitOpt.isSome := by
      rw [GateCode.readBit_classicalStep]
      simp [show notHitW < totalW by omega, hx7_clean notHitW le_rfl (by omega), hx7_any]
    by_cases hq : q = notHitW
    · subst hq
      rw [GateCode.readBit_classicalStep]
      simp [show notHitW < totalW by omega, hstep1]
    · have hq1 : ¬(q = notHitW ∧ notHitW < totalW) := fun h ↦ hq h.1
      rw [GateCode.readBit_classicalStep, ite_eq_right hq]
      simp only [GateCode.target_mk, GateCode.controls_mk, decide_eq_false hq1, Bool.false_and,
        Bool.xor_false]
      rw [GateCode.readBit_classicalStep]
      simp [GateCode.target_mk, decide_eq_false hq1]
  -- Stage 9: `x9` (`maskFan`)
  have hx9_eq : ∀ q, readBit x9 q =
      if maskFanBase ≤ q ∧ q < maskFanBase + Pm2 then !hitOpt.isSome else readBit x8 q := by
    intro q
    dsimp only [x9, maskFan]
    rw [readBit_classicalRun_fanOutTreeLayers (m := totalW) hcapM2 (by rw [← hPm2]; omega)
      (Or.inl (by omega))
      (fun j hj ↦ by
        rw [hx8_eq, ite_eq_right (by omega)]
        exact hx7_clean _ (by omega) (by rw [← hPm2] at hj; omega)) q]
    rw [← hPm2, hx8_eq, ite_eq_left rfl]
  -- Stage 10: `x10` (`maskSlot`)
  have hx10_eq : ∀ q, readBit x10 q =
      if qsMaskBase ≤ q ∧ q < qsMaskBase + (m + 2) then
        (if q - qsMaskBase < m + 1 then readBit x (s.1.getD (q - qsMaskBase) 0) else readBit x s.2)
          && !hitOpt.isSome
      else readBit x9 q := by
    intro q
    dsimp only [x10, maskSlot]
    rw [readBit_classicalRun_toffoli_range (m := totalW) (n := m + 2)
      (fun b hb ↦ by omega) (fun _ _ _ _ h ↦ by omega)
      (fun i _ b hb ↦ by
        by_cases hbm : b < m + 1
        · rw [ite_eq_left hbm]; have := hqs_lt b hbm; omega
        · rw [ite_eq_right hbm]; omega)
      (fun _ _ _ _ ↦ by omega)]
    by_cases hin : qsMaskBase ≤ q ∧ q < qsMaskBase + (m + 2)
    · rw [ite_eq_left hin]
      set b := q - qsMaskBase
      have hfind : ((List.range (m + 2)).find? fun j ↦ qsMaskBase + j == q) = some b := by
        cases hf : (List.range (m + 2)).find? fun j ↦ qsMaskBase + j == q with
        | none =>
          exfalso; have := List.find?_eq_none.mp hf b (List.mem_range.mpr (by omega))
          simp [b] at this; omega
        | some j =>
          have hsat := List.find?_some hf; simp only [beq_iff_eq] at hsat; congr 1; omega
      rw [hfind]; dsimp only
      have hclean_q : readBit x9 q = false := by
        rw [hx9_eq, ite_eq_right (by omega), hx8_eq, ite_eq_right (by omega)]
        exact hx7_clean q (by omega) (by omega)
      have hmf_b : readBit x9 (maskFanBase + b) = !hitOpt.isSome := by
        rw [hx9_eq, ite_eq_left (by omega)]
      have hc1 : readBit x9 (if b < m + 1 then s.1.getD b 0 else s.2) =
          if b < m + 1 then readBit x (s.1.getD b 0) else readBit x s.2 := by
        split_ifs with hbm
        · have hlt := hqs_lt b hbm
          rw [hx9_eq, ite_eq_right (by omega), hx8_eq, ite_eq_right (by omega), hx7_lt _ hlt]
        · rw [hx9_eq, ite_eq_right (by omega), hx8_eq, ite_eq_right (by omega), hx7_lt _ hph_lt]
      rw [hclean_q, Bool.false_xor, hc1, hmf_b]
    · rw [ite_eq_right hin]
      have hnone : ((List.range (m + 2)).find? fun j ↦ qsMaskBase + j == q) = none := by
        rw [List.find?_eq_none]; intro j hj; have := List.mem_range.mp hj
        simp only [beq_iff_eq]; omega
      rw [hnone]
  -- Stage 11: `xF = classicalRun kickL x10`
  have hxF_read : ∀ q, readBit xF q =
      if q = kickW then readBit x s.2 && (hitOpt.map Prod.snd).getD false else readBit x10 q := by
    intro q
    rw [hxF_eq]
    dsimp only [kickL]
    rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
    simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true]
    by_cases hq : q = kickW
    · subst hq
      have hclean_k : readBit x10 kickW = false := by
        rw [hx10_eq, ite_eq_right (by omega), hx9_eq, ite_eq_right (by omega), hx8_eq,
          ite_eq_right (by omega)]
        exact hx7_clean kickW (by omega) (by omega)
      have hph : readBit x10 s.2 = readBit x s.2 := by
        rw [hx10_eq, ite_eq_right (by omega), hx9_eq, ite_eq_right (by omega), hx8_eq,
          ite_eq_right (by omega), hx7_lt _ hph_lt]
      have hval : readBit x10 valOutW = (hitOpt.map Prod.snd).getD false := by
        rw [hx10_eq, ite_eq_right (by omega), hx9_eq, ite_eq_right (by omega), hx8_eq,
          ite_eq_right (by omega), hx7_val]
      simp [show kickW < totalW by omega, hclean_k, hph, hval]
    · simp [hq]
  refine ⟨fun b hb ↦ ?_, ?_, ?_⟩
  · rw [hoffQs_eq, hxF_read, ite_eq_right (by omega), hx10_eq, ite_eq_left (by omega)]
    simp [show qsMaskBase + b - qsMaskBase = b by omega, hb]
  · rw [hoffQs_eq, hxF_read, ite_eq_right (by omega), hx10_eq, ite_eq_left (by omega)]
    simp [show qsMaskBase + (m + 1) - qsMaskBase = m + 1 by omega]
  · rw [hoffKick_eq, hxF_read, ite_eq_left rfl]


end Papers.arxiv_2608_19158
