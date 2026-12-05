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
import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Circuit.Quantum.Reversible
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Closure of `BQP` and `PromiseBQP` under deterministic polynomial-time reductions

This module proves that `Cslib.Complexity.BQP` and `PromiseBQP` are closed under deterministic
polynomial-time many-one reductions. Given a polynomial-time reduction `f : α → β` and a uniform
quantum circuit family `F` deciding `B ∈ BQP encB`, we compile the bit-level and length-indicator
outputs of `f` into uniform De Morgan circuits via `CircuitValue.exists_uniformCircuits`, execute
them reversibly via `Cslib.Quantum.Reversible.codes`, copy the computed `encB (f a)` into `M(n)+1`
disjoint quantum blocks of uniform width running `F.gates L` for each candidate length
`L ≤ M(n)`, multiplex the active block's output qubit into a fresh ancilla via Toffoli gates, and
swap it to qubit `0`.

## Main results

* `Papers.arxiv_2606_19545.matrix_flatMap_hetero`: heterogeneous parallel-block matrix
  factorization for circuits acting on pairwise disjoint wire embeddings.
* `Papers.arxiv_2606_19545.polyTimeReducible_mem_BQP`: `BQP` is closed under deterministic
  polynomial-time many-one reductions.
* `Papers.arxiv_2606_19545.promise_polyTimeReducible_mem_PromiseBQP`: `PromiseBQP` is closed
  under deterministic polynomial-time promise reductions.
* `Papers.arxiv_2606_19545.npHard_NP_subset_BQP_of_mem_PromiseBQP`: if an `NP`-hard promise
  problem lies in `PromiseBQP`, then `NP enc ⊆ BQP enc` for every encoding `enc`.
-/

public section

namespace Papers.arxiv_2606_19545

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Cslib.Complexity Cslib.Circuits
open Cslib.Circuits.Boolean Turing.MultiTapeTM Finset

/-! ### Heterogeneous parallel quantum circuits -/

/-- Circuits acting on pairwise disjoint subsets of a quantum register factor entrywise as a
product of their individual unitary matrices. -/
theorem matrix_flatMap_hetero {N : ℕ}
    (blocks : List (Σ m, (Fin m ↪ Fin N) × Circuit m))
    (hdisj : blocks.Pairwise fun b₁ b₂ => ∀ i₁ i₂, b₁.2.1 i₁ ≠ b₂.2.1 i₂)
    (y x : Fin N → Bool) :
    (Circuit.matrix (blocks.flatMap fun b => Circuit.mapWires b.2.1 b.2.2) :
      Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      if ∀ j : Fin N, (∀ b ∈ blocks, ∀ i, b.2.1 i ≠ j) → y j = x j then
        (blocks.map fun b =>
          (Circuit.matrix b.2.2 : Matrix (Fin b.1 → Bool) (Fin b.1 → Bool) ℂ)
            (y ∘ b.2.1) (x ∘ b.2.1)).prod
      else 0 := by
  induction blocks generalizing y x with
  | nil =>
    simp [OneMemClass.coe_one, Matrix.one_apply, funext_iff]
  | cons b blocks ih =>
    obtain ⟨hb, hblocks⟩ := List.pairwise_cons.mp hdisj
    rw [List.flatMap_cons, Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
    simp only [ih hblocks, Circuit.matrix_mapWires, ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
    let z₀ (j : Fin N) : Bool := if ∃ i, b.2.1 i = j then y j else x j
    have hdisj' (b' : Σ m, (Fin m ↪ Fin N) × Circuit m) (hb' : b' ∈ blocks)
        (i : Fin b'.1) (i' : Fin b.1) : b'.2.1 i ≠ b.2.1 i' :=
      fun h => hb b' hb' i' i h.symm
    rw [Finset.sum_eq_single z₀]
    · have hz₀b : z₀ ∘ b.2.1 = y ∘ b.2.1 := funext fun i => ite_eq_left ⟨i, rfl⟩
      have hz₀x : AgreeOff b.2.1 z₀ x := fun j hj => ite_eq_right (by simpa using hj)
      have hcond : (∀ j, (∀ b' ∈ blocks, ∀ i, b'.2.1 i ≠ j) → y j = z₀ j) ↔
          ∀ j, (∀ b' ∈ b :: blocks, ∀ i, b'.2.1 i ≠ j) → y j = x j :=
        ⟨fun h j hj => (h j fun b' hb' => hj b' (List.mem_cons_of_mem _ hb')).trans
            (ite_eq_right fun ⟨i, hi⟩ => hj b List.mem_cons_self i hi),
          fun h j hj => by
            by_cases hj' : ∃ i, b.2.1 i = j
            · exact (ite_eq_left hj').symm
            · exact (h j (List.forall_mem_cons.mpr ⟨forall_not_of_not_exists hj', hj⟩)).trans
                (ite_eq_right hj').symm⟩
      simp only [hz₀x, true_and, hcond, hz₀b, List.map_cons, List.prod_cons]
      split_ifs
      · have hz₀L (b' : Σ m, (Fin m ↪ Fin N) × Circuit m) (hb' : b' ∈ blocks) :
            z₀ ∘ b'.2.1 = x ∘ b'.2.1 :=
          funext fun i => ite_eq_right fun ⟨i', hi'⟩ => hdisj' b' hb' i i' hi'.symm
        rw [List.map_congr_left fun b' hb' => by rw [hz₀L b' hb'], mul_comm]
      · rfl
    · intro z _ hz
      refine ite_eq_right fun ⟨h₁, h₂⟩ => hz (funext fun j => ?_)
      by_cases hj : ∃ i, b.2.1 i = j
      · obtain ⟨i, rfl⟩ := hj
        exact (h₂ (b.2.1 i) fun b' hb' i' => hdisj' b' hb' i' i).symm.trans
          (ite_eq_left ⟨i, rfl⟩).symm
      · exact (h₁ j (forall_not_of_not_exists hj)).trans (ite_eq_right hj).symm
    · exact fun h => absurd (Finset.mem_univ _) h

/-! ### Uniform Boolean circuit compilation for polynomial-time reductions -/

private def selBits (width index : ℕ) : List Bool :=
  List.replicate index true ++ List.replicate (width - index) false

private theorem length_selBits {width index : ℕ} (h : index ≤ width) :
    (selBits width index).length = width := by
  simp only [selBits, List.length_append, List.length_replicate]
  omega

private theorem count_selBits (width index : ℕ) : (selBits width index).count true = index := by
  have hz : (List.replicate (width - index) false).count true = 0 := by grind
  simp [selBits, hz]

private def redPrefix (M : ℕ → ℕ) (n j : ℕ) : List Bool :=
  Turing.MultiTapeTM.frame (selBits (2 * M n + 1) j)

private theorem length_redPrefix (M : ℕ → ℕ) (n : ℕ) {j : ℕ} (hj : j ≤ 2 * M n + 1) :
    (redPrefix M n j).length = 2 * (2 * M n + 1) + 1 := by
  simp only [redPrefix, length_frame, length_selBits hj]

private theorem polytime_redPrefix {M : ℕ → ℕ}
    (hM : ComputableInPolyTime M encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × ℕ => redPrefix M p.1 p.2)
      (encPair encUnary encUnary) encBits := by
  have hframe : ComputableInPolyTime Turing.MultiTapeTM.frame encBits encBits :=
    ComputableInPolyTime.frame
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.fst encUnary encUnary
  have hj : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd encUnary encUnary
  have hwidth : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * M p.1 + 1)
      (encPair encUnary encUnary) encUnary := by
    have hM' := hM.comp hn
    fun_prop
  have hrest := ComputableInPolyTime.unary_sub' hwidth hj
  have hones : ComputableInPolyTime (fun p : ℕ × ℕ => List.replicate p.2 true)
      (encPair encUnary encUnary) encBits := (ComputableInPolyTime.bitsReplicate true).comp hj
  have hzeros : ComputableInPolyTime (fun p : ℕ × ℕ => List.replicate (2 * M p.1 + 1 - p.2) false)
      (encPair encUnary encUnary) encBits := (ComputableInPolyTime.bitsReplicate false).comp hrest
  exact hframe.comp (ComputableInPolyTime.bitsAppend hones hzeros)

private theorem polytime_redOutBit {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encA encB)
    {M : ℕ → ℕ} (hM : ComputableInPolyTime M encUnary encUnary) :
    ComputableInPolyTime
      (fun p : List Bool × α =>
        let k := p.1.count true
        let y := encB (f p.2)
        let m := M (encA p.2).length
        if k < m then y.getD k false else decide (y.length = k - m))
      (encPair encBits encA) encBool := by
  have hp1 : ComputableInPolyTime (fun p : List Bool × α => p.1) (encPair encBits encA) encBits :=
    ComputableInPolyTime.fst encBits encA
  have hp2 : ComputableInPolyTime (fun p : List Bool × α => p.2) (encPair encBits encA) encA :=
    ComputableInPolyTime.snd encBits encA
  have hk : ComputableInPolyTime (fun p : List Bool × α => p.1.count true)
      (encPair encBits encA) encUnary := by
    fun_prop
  have hy : ComputableInPolyTime (fun p : List Bool × α => encB (f p.2))
      (encPair encBits encA) encBits :=
    ComputableInPolyTime.encoding_comp (hf.comp hp2)
  have hlenA : ComputableInPolyTime (fun p : List Bool × α => (encA p.2).length)
      (encPair encBits encA) encUnary := by
    have hA : ComputableInPolyTime (fun p : List Bool × α => encA p.2)
        (encPair encBits encA) encBits := ComputableInPolyTime.encoding_comp hp2
    fun_prop
  have hm : ComputableInPolyTime (fun p : List Bool × α => M (encA p.2).length)
      (encPair encBits encA) encUnary := hM.comp hlenA
  have hcond : ComputableInPolyTime
      (fun p : List Bool × α => decide (p.1.count true < M (encA p.2).length))
      (encPair encBits encA) encBool := by
    fun_prop
  have hthen : ComputableInPolyTime
      (fun p : List Bool × α => (encB (f p.2)).getD (p.1.count true) false)
      (encPair encBits encA) encBool :=
    ComputableInPolyTime.bitsGetDWithInput hy hk false
  have hlenY : ComputableInPolyTime (fun p : List Bool × α => (encB (f p.2)).length)
      (encPair encBits encA) encUnary := by
    fun_prop
  have hsub : ComputableInPolyTime
      (fun p : List Bool × α => p.1.count true - M (encA p.2).length)
      (encPair encBits encA) encUnary :=
    ComputableInPolyTime.unary_sub' hk hm
  have helse : ComputableInPolyTime
      (fun p : List Bool × α => decide ((encB (f p.2)).length =
        p.1.count true - M (encA p.2).length))
      (encPair encBits encA) encBool :=
    (ComputableInPolyTime.unary_beq hlenY hsub).of_enc_eq fun p =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
  exact ComputableInPolyTime.ite_decide hcond hthen helse

private theorem exists_reduction_outputBits {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encA encB)
    {M : ℕ → ℕ} (hM : ComputableInPolyTime M encUnary encUnary) :
    ∃ cs : (n : ℕ) → ℕ → Circuit signature n 1,
      ComputableInPolyTime (fun p : ℕ × ℕ => (cs p.1 p.2).code)
        (encPair encUnary encUnary) encCode ∧
      (∀ n j, j ≤ 2 * M n + 1 → (cs n j).size = (cs n 0).size) ∧
      ∀ a j, j ≤ 2 * M (encA a).length + 1 →
        (cs (encA a).length j).eval interpretation
            (BitString.ofList (encA a).length (encA a)) 0 =
          if j < M (encA a).length then (encB (f a)).getD j false
          else decide ((encB (f a)).length = j - M (encA a).length) := by
  obtain ⟨circuits, hcode, hcorrect⟩ :=
    CircuitValue.exists_uniformCircuits (polytime_redOutBit hf hM)
  let cs (n j : ℕ) : Circuit signature n 1 :=
    prefixCircuit (redPrefix M n j) (circuits ((redPrefix M n j).length + n))
  have hprefix := polytime_redPrefix hM
  have hcs_code : ComputableInPolyTime (fun p : ℕ × ℕ => (cs p.1 p.2).code)
      (encPair encUnary encUnary) encCode := by
    have hlen : ComputableInPolyTime (fun p : ℕ × ℕ => (redPrefix M p.1 p.2).length + p.1)
        (encPair encUnary encUnary) encUnary := by
      fun_prop
    have h := computableInPolyTime_prefixCode hprefix
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encUnary))
      (hcode.comp hlen)
    exact h.of_enc_eq fun p => congrArg encCode (code_prefixCircuit _ _)
  refine ⟨cs, hcs_code, fun n j hj => ?_, fun a j _ => ?_⟩
  · simp only [cs, size_prefixCircuit]
    rw [length_redPrefix M n hj, length_redPrefix M n (Nat.zero_le _)]
  · let n := (encA a).length
    let r := redPrefix M n j
    let x : Fin n → Bool := BitString.ofList n (encA a)
    have hx_ofFn : List.ofFn x = encA a := by
      refine List.ext_getElem (by simp [n]) fun i hi hi' => ?_
      simp [x, BitString.ofList, List.getElem?_eq_getElem hi']
    have hcorrectOfFn (p : List Bool × α) (N : ℕ) (y : Fin N → Bool)
        (hy : encPair encBits encA p = List.ofFn y) :
        (circuits N).eval interpretation y 0 =
          (let k := p.1.count true
           let y' := encB (f p.2)
           let m := M (encA p.2).length
           if k < m then y'.getD k false else decide (y'.length = k - m)) := by
      obtain rfl : N = (encPair encBits encA p).length := by
        simpa using (congrArg List.length hy).symm
      have hw : (fun i : Fin (encPair encBits encA p).length =>
          (encPair encBits encA p)[i]) = y :=
        List.ofFn_injective (List.ofFn_getElem.trans hy)
      exact hw ▸ hcorrect p
    have hin : encPair encBits encA (selBits (2 * M n + 1) j, a) = r ++ encA a := by
      simp [encPair_apply, encBits_apply, r, redPrefix]
    have hw : List.ofFn (Fin.append (fun i : Fin r.length => r[i.val]) x) = r ++ encA a := by
      rw [List.ofFn_fin_append, List.ofFn_getElem, hx_ofFn]
    change (prefixCircuit r (circuits (r.length + n))).eval interpretation x 0 = _
    rw [eval_prefixCircuit]
    simpa only [count_selBits, n] using
      hcorrectOfFn (selBits (2 * M n + 1) j, a) _ _ (hin.trans hw.symm)

/-- Compile a polynomial-time reduction `f : α → β` into uniform De Morgan circuits outputting the
first `M(n)` bits of `encB (f a)` followed by `M(n) + 1` one-hot length indicators for
`(encB (f a)).length`. -/
private theorem exists_reduction_circuits {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encA encB) :
    ∃ (c d : ℕ) (redC : (n : ℕ) → Circuit signature n (2 * (c * (n + 1) ^ d) + 1)),
      (∀ a, (encB (f a)).length ≤ c * ((encA a).length + 1) ^ d) ∧
      ComputableInPolyTime (fun n => (redC n).code) encUnary encCode ∧
      ∀ a (j : Fin (2 * (c * ((encA a).length + 1) ^ d) + 1)),
        (redC (encA a).length).eval interpretation
            (BitString.ofList (encA a).length (encA a)) j =
          if j.val < c * ((encA a).length + 1) ^ d then (encB (f a)).getD j.val false
          else decide ((encB (f a)).length = j.val - c * ((encA a).length + 1) ^ d) := by
  obtain ⟨c, d, hbound⟩ := hf.polyBounded_length.exists_le
  let M (n : ℕ) : ℕ := c * (n + 1) ^ d
  have hM : ComputableInPolyTime M encUnary encUnary := by
    change ComputableInPolyTime (fun n => c * (n + 1) ^ d) encUnary encUnary
    have hpow : ComputableInPolyTime (fun n : ℕ => (n + 1) ^ d) encUnary encUnary :=
      (ComputableInPolyTime.unary_pow d).comp (by fun_prop)
    fun_prop
  obtain ⟨cs, hcs_code, hcs_size, hcs_eval⟩ := exists_reduction_outputBits hf hM
  let redC (n : ℕ) : Circuit signature n (2 * M n + 1) :=
    Circuit.pi (fun j : Fin (2 * M n + 1) => cs n j.val)
  have hzero : ComputableInPolyTime (fun n => (cs n 0).code) encUnary encCode :=
    hcs_code.comp ((ComputableInPolyTime.id' (encIn := encUnary)).prod
      (ComputableInPolyTime.const 0))
  have hblock : ComputableInPolyTime (fun n => (cs n 0).size) encUnary encNat :=
    ((ComputableInPolyTime.length_list_binary encGate).comp hzero.fst').of_enc_eq fun n =>
      congrArg encNat (Circuit.length_code_fst (cs n 0)).symm
  have hR : ComputableInPolyTime (fun n => 2 * M n + 1) encUnary encUnary := by
    fun_prop
  have hlist : ComputableInPolyTime
      (fun n => (List.range (2 * M n + 1)).map fun j => (cs n j).code)
      encUnary (encList encCode) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hR) hcs_code
  have hlistEq (n : ℕ) :
      (List.range (2 * M n + 1)).map (fun j => (cs n j).code) =
        List.ofFn (fun j : Fin (2 * M n + 1) => (cs n j.val).code) := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have hcompiled := computableInPolyTime_bundleCode
    ComputableInPolyTime.unary_to_binary hblock hlist
  refine ⟨c, d, redC, hbound, hcompiled.of_enc_eq fun n => congrArg encCode ?_, fun a j => ?_⟩
  · rw [hlistEq, bundleCode_code _ _ (fun j => hcs_size n j.val j.isLt.le)]
  · rw [congrFun (Circuit.eval_pi _ _) j]
    exact hcs_eval a j.val j.isLt.le

/-! ### Classical steps and register layout for the composed quantum family -/

private def redCopyCodes (M base W : ℕ) (outs : List ℕ) : List GateCode :=
  (List.range (M + 1)).flatMap fun L =>
    (List.range L).map fun j => (false, base + L * W + j, [outs.getD j 0])

private def redParCodes (F : UniformCircuitFamily) (M base W : ℕ) : List GateCode :=
  (List.range (M + 1)).flatMap fun L => (F.gates L).map (GateCode.shift (base + L * W))

private def redMuxCodes (M base W ans : ℕ) (outs : List ℕ) : List GateCode :=
  (List.range (M + 1)).map fun L => (false, ans, [outs.getD (M + L) 0, base + L * W])

private theorem isClassical_redCopyCodes {M base W totalW : ℕ} {outs : List ℕ}
    (houts : ∀ j < M, outs.getD j 0 < base) (hMW : M ≤ W)
    (htotal : base + (M + 1) * W ≤ totalW) :
    IsClassical totalW (redCopyCodes M base W outs) := by
  refine IsClassical.flatMap fun L hL => fun g hg => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  have hL' : L < M + 1 := List.mem_range.mp hL
  have hj' : j < L := List.mem_range.mp hj
  have hctl : outs.getD j 0 < base := houts j (by omega)
  have htgt : base + L * W + j < totalW := by
    have hmul : (L + 1) * W ≤ (M + 1) * W := Nat.mul_le_mul_right W (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega

private theorem readBit_classicalRun_redCopyCodes {M base W totalW : ℕ} {outs : List ℕ}
    (houts : ∀ j < M, outs.getD j 0 < base) (hMW : M ≤ W) (hW : 0 < W)
    (htotal : base + (M + 1) * W ≤ totalW) (X : Fin totalW → Bool)
    (hX : ∀ p, base ≤ p → readBit X p = false) (p : ℕ) :
    readBit (classicalRun (redCopyCodes M base W outs) X) p =
      if ∃ L < M + 1, ∃ j < L, p = base + L * W + j then
        readBit X (outs.getD ((p - base) % W) 0)
      else readBit X p := by
  have hread : ∀ g ∈ redCopyCodes M base W outs, ∀ g' ∈ redCopyCodes M base W outs,
      g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    simp only [redCopyCodes, List.mem_flatMap, List.mem_map, List.mem_range] at hg hg'
    obtain ⟨L, hL, j, hj, rfl⟩ := hg
    obtain ⟨L', hL', j', hj', rfl⟩ := hg'
    have hctl : outs.getD j' 0 < base := houts j' (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  rw [GateCode.readBit_classicalRun_of_forall_notMem
    (isClassical_redCopyCodes houts hMW htotal) hread, redCopyCodes, List.foldl_flatMap]
  have hinner (b : Bool) (L : ℕ) (hL : L < M + 1) :
      ((List.range L).map fun j => ((false, base + L * W + j, [outs.getD j 0]) : GateCode)).foldl
        (fun b g => b ^^ (decide (p = g.2.1) && g.2.2.all (readBit X))) b =
      (b ^^ (decide (∃ j < L, p = base + L * W + j) &&
        readBit X (outs.getD ((p - base) % W) 0))) := by
    rw [List.foldl_map]
    by_cases hp : ∃ j < L, p = base + L * W + j
    · obtain ⟨j₀, hj₀, rfl⟩ := hp
      rw [GateCode.foldl_xor_range L j₀ _ _ fun j _ hne => by simp [Ne.symm hne]]
      have hmod : (base + L * W + j₀ - base) % W = j₀ := by
        rw [show base + L * W + j₀ - base = j₀ + L * W by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      simp [hj₀, hmod]
    · have hp' : ∀ j < L, p ≠ base + L * W + j := fun j hj h => hp ⟨j, hj, h⟩
      rw [GateCode.foldl_xor_range L L _ _ fun j hj _ => by simp [hp' j hj]]
      simp [hp]
  have hfold_eq :
      (List.range (M + 1)).foldl
        (fun b L => ((List.range L).map fun j =>
          ((false, base + L * W + j, [outs.getD j 0]) : GateCode)).foldl
          (fun b g => b ^^ (decide (p = g.2.1) && g.2.2.all (readBit X))) b)
        (readBit X p) =
      (List.range (M + 1)).foldl
        (fun b L => b ^^ (decide (∃ j < L, p = base + L * W + j) &&
          readBit X (outs.getD ((p - base) % W) 0)))
        (readBit X p) := by
    suffices ∀ (l : List ℕ) (b : Bool), (∀ L ∈ l, L < M + 1) →
        l.foldl (fun b L => ((List.range L).map fun j =>
          ((false, base + L * W + j, [outs.getD j 0]) : GateCode)).foldl
          (fun b g => b ^^ (decide (p = g.2.1) && g.2.2.all (readBit X))) b) b =
        l.foldl (fun b L => b ^^ (decide (∃ j < L, p = base + L * W + j) &&
          readBit X (outs.getD ((p - base) % W) 0))) b from
      this _ _ fun L hL => List.mem_range.mp hL
    intro l
    induction l with
    | nil => intro b _; rfl
    | cons L l ih =>
      intro b hl
      simp only [List.foldl_cons]
      rw [hinner b L (hl L List.mem_cons_self)]
      exact ih _ fun L' hL' => hl L' (List.mem_cons_of_mem _ hL')
  rw [hfold_eq]
  by_cases hp : ∃ L < M + 1, ∃ j < L, p = base + L * W + j
  · obtain ⟨L₀, hL₀, j₀, hj₀, rfl⟩ := hp
    rw [ite_eq_left ⟨L₀, hL₀, j₀, hj₀, rfl⟩,
      GateCode.foldl_xor_range (M + 1) L₀ _ _ fun L hL hne => ?_]
    · rw [hX _ (by omega)]
      simp [hL₀, hj₀]
    · refine Bool.and_eq_false_iff.mpr (Or.inl (decide_eq_false fun ⟨j, hj, h⟩ => ?_))
      have hsub : L₀ * W + j₀ = L * W + j := by omega
      have hdiv := congrArg (· / W) hsub
      rw [show L₀ * W + j₀ = j₀ + L₀ * W by omega, show L * W + j = j + L * W by omega,
        Nat.add_mul_div_right _ _ hW, Nat.add_mul_div_right _ _ hW,
        Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at hdiv
      omega
  · rw [ite_eq_right hp, GateCode.foldl_xor_range (M + 1) (M + 1) _ _ fun L hL _ => ?_]
    · simp
    · exact Bool.and_eq_false_iff.mpr
        (Or.inl (decide_eq_false fun ⟨j, hj, h⟩ => hp ⟨L, hL, j, hj, h⟩))

private theorem isClassical_redMuxCodes {M base W ans totalW : ℕ} {outs : List ℕ}
    (houts : ∀ L < M + 1, outs.getD (M + L) 0 < base) (hW : 0 < W)
    (hans : base + (M + 1) * W ≤ ans) (htotal : ans < totalW) :
    IsClassical totalW (redMuxCodes M base W ans outs) := by
  intro g hg
  obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hg
  have hL' : L < M + 1 := List.mem_range.mp hL
  have hctl : outs.getD (M + L) 0 < base := houts L hL'
  have hblk : base + L * W < ans := by
    have hmul : (L + 1) * W ≤ (M + 1) * W := Nat.mul_le_mul_right W (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega

private theorem readBit_classicalRun_redMuxCodes {M base W ans totalW : ℕ} {outs : List ℕ}
    (houts : ∀ L < M + 1, outs.getD (M + L) 0 < base) (hW : 0 < W)
    (hans : base + (M + 1) * W ≤ ans) (htotal : ans < totalW)
    (Y : Fin totalW → Bool) (hYans : readBit Y ans = false)
    {L₀ : ℕ} (hL₀ : L₀ < M + 1)
    (hYlen : ∀ L < M + 1, readBit Y (outs.getD (M + L) 0) = decide (L = L₀)) :
    readBit (classicalRun (redMuxCodes M base W ans outs) Y) ans =
      readBit Y (base + L₀ * W) := by
  have hread : ∀ g ∈ redMuxCodes M base W ans outs, ∀ g' ∈ redMuxCodes M base W ans outs,
      g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hg
    obtain ⟨L', hL', rfl⟩ := List.mem_map.mp hg'
    have hL'' : L' < M + 1 := List.mem_range.mp hL'
    have hctl : outs.getD (M + L') 0 < base := houts L' hL''
    have hblk : base + L' * W < ans := by
      have hmul : (L' + 1) * W ≤ (M + 1) * W := Nat.mul_le_mul_right W (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  rw [GateCode.readBit_classicalRun_of_forall_notMem
    (isClassical_redMuxCodes houts hW hans htotal) hread, redMuxCodes, List.foldl_map]
  rw [GateCode.foldl_xor_range (M + 1) L₀ _ _ fun L hL hne => ?_]
  · simp only [GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true, decide_true,
      Bool.true_and, hL₀, hYans, Bool.false_xor]
    rw [hYlen L₀ hL₀]
    simp
  · simp only [GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true, decide_true,
      Bool.true_and]
    rw [hYlen L hL]
    simp [hne]

/-! ### `BQP` and `PromiseBQP` closure under polynomial-time reductions -/

private theorem polytime_list_getD_nat {γ : Type} {enc : γ ↪ List Bool}
    {l : γ → List ℕ} {i : γ → ℕ}
    (hl : ComputableInPolyTime l enc (encList encNat))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => (l x).getD (i x) 0) enc encNat :=
  ComputableInPolyTime.listGetDWithInput hl hi 0

/-- **`BQP` is closed under deterministic polynomial-time many-one reductions.** -/
theorem polyTimeReducible_mem_BQP {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β}
    (hred : Cslib.Complexity.PolyTimeReducible encA encB A B) (hB : B ∈ BQP encB) :
    A ∈ BQP encA := by
  rw [Cslib.Complexity.polyTimeReducible_iff_manyOneReducibleBy] at hred
  obtain ⟨f, hf, hiff⟩ := hred
  rw [mem_BQP] at hB ⊢
  obtain ⟨F, hF⟩ := hB
  obtain ⟨c, d, redC, hbound, hredCode, hredEval⟩ := exists_reduction_circuits hf
  let M (n : ℕ) : ℕ := c * (n + 1) ^ d
  have hM_poly : ComputableInPolyTime M encUnary encUnary := by
    have hpow : ComputableInPolyTime (fun n : ℕ => (n + 1) ^ d) encUnary encUnary :=
      (ComputableInPolyTime.unary_pow d).comp (by fun_prop)
    change ComputableInPolyTime (fun n => c * (n + 1) ^ d) encUnary encUnary
    fun_prop
  have hM_pb : Cslib.PolynomiallyBounded (fun n => M n + 1) := by
    rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨c + 1, d, fun n => ?_⟩
    have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    change c * (n + 1) ^ d + 1 ≤ (c + 1) * (n + 1) ^ d
    rw [Nat.add_mul, Nat.one_mul]
    omega
  obtain ⟨cw, dw, hWbound⟩ := ComputableInPolyTime.indexed_polynomial_bound
    (f := fun _ L => F.width L) (count := fun n => M n + 1)
    (F.computableInPolyTime_width.comp (ComputableInPolyTime.snd encUnary encUnary)) hM_pb
  let W (n : ℕ) : ℕ := max (M n + 1) (cw * (n + 1) ^ dw)
  let z (n : ℕ) : ℕ := n + (redC n).code.1.length
  let base (n : ℕ) : ℕ := z n + 1
  let ans (n : ℕ) : ℕ := base n + (M n + 1) * W n
  let totalW (n : ℕ) : ℕ := ans n + 1
  have hW_pos (n : ℕ) : 0 < W n := by
    dsimp only [W]; omega
  have hM_le_W (n : ℕ) : M n ≤ W n := by
    dsimp only [W]; omega
  have hFwidth_le_W (n L : ℕ) (hL : L < M n + 1) : F.width L ≤ W n := by
    dsimp only [W]
    exact le_trans (hWbound n L hL) (le_max_right _ _)
  have hred_outs (n : ℕ) :
      (redC n).code.2.length = 2 * M n + 1 ∧ ∀ i ∈ (redC n).code.2, i < z n := by
    have hsome : (Circuit.ofCode n (2 * M n + 1) (redC n).code).isSome := by
      rw [Circuit.ofCode_code]; rfl
    have hiff' := (Circuit.isSome_ofCode_iff (n := n) (m := 2 * M n + 1)
      (code := (redC n).code)).mp hsome
    exact ⟨hiff'.2.1, hiff'.2.2⟩
  have hred_out_lt (n j : ℕ) (hj : j < 2 * M n + 1) : (redC n).code.2.getD j 0 < z n := by
    have hlen : (redC n).code.2.length = 2 * M n + 1 := (hred_outs n).1
    have hj' : j < (redC n).code.2.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    exact (hred_outs n).2 _ (List.getElem_mem hj')
  let gates (n : ℕ) : List GateCode :=
    Reversible.codes n (z n) (redC n).code.1 ++
      (redCopyCodes (M n) (base n) (W n) (redC n).code.2 ++
        (redParCodes F (M n) (base n) (W n) ++
          (redMuxCodes (M n) (base n) (W n) (ans n) (redC n).code.2 ++
            GateCode.swapCodes (ans n))))
  have hW_poly : ComputableInPolyTime W encUnary encUnary := by
    have hpow : ComputableInPolyTime (fun n : ℕ => (n + 1) ^ dw) encUnary encUnary :=
      (ComputableInPolyTime.unary_pow dw).comp (by fun_prop)
    have hcw : ComputableInPolyTime (fun n : ℕ => cw * (n + 1) ^ dw) encUnary encUnary := by
      fun_prop
    have hM1 : ComputableInPolyTime (fun n : ℕ => M n + 1) encUnary encUnary := by fun_prop
    exact ComputableInPolyTime.unary_max.comp (hM1.prod hcw)
  have hz_poly : ComputableInPolyTime z encUnary encUnary := by
    have hfst : ComputableInPolyTime (fun n => (redC n).code.1) encUnary (encList encGate) :=
      hredCode.fst'
    change ComputableInPolyTime (fun n => n + (redC n).code.1.length) encUnary encUnary
    fun_prop
  have hbase_poly : ComputableInPolyTime base encUnary encUnary := by
    change ComputableInPolyTime (fun n => z n + 1) encUnary encUnary
    fun_prop
  have hans_poly : ComputableInPolyTime ans encUnary encUnary := by
    change ComputableInPolyTime (fun n => base n + (M n + 1) * W n) encUnary encUnary
    fun_prop
  have htotalW_poly : ComputableInPolyTime totalW encUnary encUnary := by
    change ComputableInPolyTime (fun n => ans n + 1) encUnary encUnary
    fun_prop
  have hgates_poly : ComputableInPolyTime gates encUnary (encList encGateCode) := by
    have hrev : ComputableInPolyTime (fun n => Reversible.codes n (z n) (redC n).code.1)
        encUnary (encList encGateCode) :=
      Reversible.computableInPolyTime_codes (by fun_prop) hz_poly hredCode.fst'
    have houts_poly : ComputableInPolyTime (fun n => (redC n).code.2) encUnary (encList encNat) :=
      hredCode.snd'
    have houts_unary : ComputableInPolyTime (fun p : ℕ × ℕ => (redC p.1).code.2.getD p.2 0)
        (encPair encUnary encUnary) encUnary := by
      have hbin := polytime_list_getD_nat
        (houts_poly.comp (ComputableInPolyTime.fst encUnary encUnary))
        (ComputableInPolyTime.snd encUnary encUnary)
      have hle : ∀ p : ℕ × ℕ, (redC p.1).code.2.getD p.2 0 ≤ z p.1 := by
        intro ⟨n, j⟩
        by_cases hj : j < 2 * M n + 1
        · exact (hred_out_lt n j hj).le
        · have hlen := (hred_outs n).1
          dsimp only
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          exact Nat.zero_le _
      have hz_p : ComputableInPolyTime (fun p : ℕ × ℕ => z p.1)
          (encPair encUnary encUnary) encUnary :=
        hz_poly.comp (ComputableInPolyTime.fst encUnary encUnary)
      exact ComputableInPolyTime.binary_to_unary_bounded hbin hz_p hle
    have hcopy : ComputableInPolyTime
        (fun n => redCopyCodes (M n) (base n) (W n) (redC n).code.2)
        encUnary (encList encGateCode) := by
      unfold redCopyCodes
      have hinner : ComputableInPolyTime
          (fun p : (ℕ × ℕ) × ℕ =>
            ((false, base p.1.1 + p.1.2 * W p.1.1 + p.2,
              [(redC p.1.1).code.2.getD p.2 0]) : GateCode))
          (encPair (encPair encUnary encUnary) encUnary) encGateCode := by
        have hp11 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1)
            (encPair (encPair encUnary encUnary) encUnary) encUnary := by fun_prop
        have hp12 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
            (encPair (encPair encUnary encUnary) encUnary) encUnary := by fun_prop
        have hp2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
            (encPair (encPair encUnary encUnary) encUnary) encUnary := by fun_prop
        have hctl : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (redC p.1.1).code.2.getD p.2 0)
            (encPair (encPair encUnary encUnary) encUnary) encUnary :=
          houts_unary.comp (hp11.prod hp2)
        have htgt : ComputableInPolyTime
            (fun p : (ℕ × ℕ) × ℕ => base p.1.1 + p.1.2 * W p.1.1 + p.2)
            (encPair (encPair encUnary encUnary) encUnary) encUnary := by
          have hb := hbase_poly.comp hp11
          have hw := hW_poly.comp hp11
          fun_prop
        have hlist1 : ComputableInPolyTime
            (fun p : (ℕ × ℕ) × ℕ => [(redC p.1.1).code.2.getD p.2 0])
            (encPair (encPair encUnary encUnary) encUnary) (encList encUnary) := by
          fun_prop
        exact (ComputableInPolyTime.const false).prod (htgt.prod hlist1)
      have hrow : ComputableInPolyTime
          (fun p : ℕ × ℕ => (List.range p.2).map fun j =>
            ((false, base p.1 + p.2 * W p.1 + j, [(redC p.1).code.2.getD j 0]) : GateCode))
          (encPair encUnary encUnary) (encList encGateCode) :=
        ComputableInPolyTime.mapWithInput
          (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encUnary encUnary)) hinner
      exact ComputableInPolyTime.flatMapWithInput
        (ComputableInPolyTime.range.comp (by fun_prop)) hrow
    have hpar : ComputableInPolyTime (fun n => redParCodes F (M n) (base n) (W n))
        encUnary (encList encGateCode) := by
      have hshift (o : ℕ) : GateCode.shift o = fun g => (g.1, g.2.1 + o, g.2.2.map (· + o)) := rfl
      simp only [redParCodes, hshift]
      have hFg := F.computableInPolyTime_gates
      fun_prop
    have hmux : ComputableInPolyTime
        (fun n => redMuxCodes (M n) (base n) (W n) (ans n) (redC n).code.2)
        encUnary (encList encGateCode) := by
      unfold redMuxCodes
      have hgate : ComputableInPolyTime
          (fun p : ℕ × ℕ =>
            ((false, ans p.1,
              [(redC p.1).code.2.getD (M p.1 + p.2) 0, base p.1 + p.2 * W p.1]) : GateCode))
          (encPair encUnary encUnary) encGateCode := by
        have hp1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1)
            (encPair encUnary encUnary) encUnary := ComputableInPolyTime.fst encUnary encUnary
        have hp2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2)
            (encPair encUnary encUnary) encUnary := ComputableInPolyTime.snd encUnary encUnary
        have hans' := hans_poly.comp hp1
        have hidx : ComputableInPolyTime (fun p : ℕ × ℕ => M p.1 + p.2)
            (encPair encUnary encUnary) encUnary := by
          have := hM_poly.comp hp1; fun_prop
        have hctl1 := houts_unary.comp (hp1.prod hidx)
        have hctl2 : ComputableInPolyTime (fun p : ℕ × ℕ => base p.1 + p.2 * W p.1)
            (encPair encUnary encUnary) encUnary := by
          have := hbase_poly.comp hp1; have := hW_poly.comp hp1; fun_prop
        have hctls : ComputableInPolyTime
            (fun p : ℕ × ℕ =>
              [(redC p.1).code.2.getD (M p.1 + p.2) 0, base p.1 + p.2 * W p.1])
            (encPair encUnary encUnary) (encList encUnary) := by
          fun_prop
        exact (ComputableInPolyTime.const false).prod (hans'.prod hctls)
      exact ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp (by fun_prop)) hgate
    have hswap : ComputableInPolyTime (fun n => GateCode.swapCodes (ans n))
        encUnary (encList encGateCode) := by
      unfold GateCode.swapCodes GateCode.swapWireCodes
      fun_prop
    unfold gates
    fun_prop
  let G : UniformCircuitFamily :=
    { width := totalW
      gates := gates
      computableInPolyTime_width := htotalW_poly
      computableInPolyTime_gates := hgates_poly
      le_width := fun n => by dsimp only [totalW, ans, base, z]; omega
      width_pos := fun n => by dsimp only [totalW]; omega
      wellFormed := fun n g hg => by
        dsimp only [gates] at hg
        rcases List.mem_append.mp hg with hg | hg
        · have hz_lt : z n < totalW n := by
            change z n < (z n + 1) + (M n + 1) * W n + 1; omega
          exact (Reversible.isClassical_codes (z := z n) le_rfl hz_lt g hg).2
        rcases List.mem_append.mp hg with hg | hg
        · have htot : base n + (M n + 1) * W n ≤ totalW n := by
            change base n + (M n + 1) * W n ≤ base n + (M n + 1) * W n + 1; omega
          exact (isClassical_redCopyCodes (fun j hj => by
            have := hred_out_lt n j (by omega)
            change (redC n).code.2.getD j 0 < z n + 1; omega)
            (hM_le_W n) htot g hg).2
        rcases List.mem_append.mp hg with hg | hg
        · simp only [redParCodes, List.mem_flatMap, List.mem_map, List.mem_range] at hg
          obtain ⟨L, hL, g₀, hg₀, rfl⟩ := hg
          have hboundL : base n + L * W n + F.width L ≤ totalW n := by
            have hfw := hFwidth_le_W n L hL
            have hmul : (L + 1) * W n ≤ (M n + 1) * W n := Nat.mul_le_mul_right (W n) (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hmul
            change base n + L * W n + F.width L ≤ base n + (M n + 1) * W n + 1
            omega
          exact (F.wellFormed L g₀ hg₀).shift hboundL
        rcases List.mem_append.mp hg with hg | hg
        · have hans_lt : ans n < totalW n := by change ans n < ans n + 1; omega
          exact (isClassical_redMuxCodes (fun L hL => by
            have := hred_out_lt n (M n + L) (by omega)
            change (redC n).code.2.getD (M n + L) 0 < z n + 1; omega)
            (hW_pos n) le_rfl hans_lt g hg).2
        · have hans_pos : 0 < ans n := by
            change 0 < (z n + 1) + (M n + 1) * W n; omega
          have hans_lt : ans n < totalW n := by change ans n < ans n + 1; omega
          exact (GateCode.isClassical_swapCodes hans_pos hans_lt g hg).2 }
  refine ⟨G, fun a => ?_⟩
  have hacc : G.acceptProb (encA a) = F.acceptProb (encB (f a)) := by
    set n := (encA a).length
    set y := encB (f a)
    set L₀ := y.length
    have hL₀ : L₀ < M n + 1 := by
      have := hbound a
      change L₀ ≤ M n at this
      omega
    set N := totalW n
    have hrev_cl : IsClassical N (Reversible.codes n (z n) (redC n).code.1) :=
      Reversible.isClassical_codes le_rfl (by change z n < (z n + 1) + (M n + 1) * W n + 1; omega)
    have hcopy_cl : IsClassical N (redCopyCodes (M n) (base n) (W n) (redC n).code.2) :=
      isClassical_redCopyCodes (fun j hj => by
        have := hred_out_lt n j (by omega); change _ < z n + 1; omega)
        (hM_le_W n) (by change base n + (M n + 1) * W n ≤ base n + (M n + 1) * W n + 1; omega)
    have hmux_cl : IsClassical N (redMuxCodes (M n) (base n) (W n) (ans n) (redC n).code.2) :=
      isClassical_redMuxCodes (fun L hL => by
        have := hred_out_lt n (M n + L) (by omega); change _ < z n + 1; omega)
        (hW_pos n) le_rfl (by change ans n < ans n + 1; omega)
    have hswap_cl : IsClassical N (GateCode.swapCodes (ans n)) :=
      GateCode.isClassical_swapCodes (by change 0 < (z n + 1) + (M n + 1) * W n; omega)
        (by change ans n < ans n + 1; omega)
    set X₁ := classicalRun (Reversible.codes n (z n) (redC n).code.1) (inputState N (encA a)) with
      hX₁def
    set X₂ := classicalRun (redCopyCodes (M n) (base n) (W n) (redC n).code.2) X₁ with hX₂def
    have hX₁_read (p : ℕ) :
        readBit X₁ p = (evalCode interpretation false (encA a) (redC n).code.1).getD p false :=
      Reversible.readBit_classicalRun_codes le_rfl
        (by change z n < (z n + 1) + (M n + 1) * W n + 1; omega)
        rfl (fun q => readBit_inputState
          (by change n ≤ (n + (redC n).code.1.length + 1) + (M n + 1) * W n + 1; omega) q) p
    have hX₁_high (p : ℕ) (hp : base n ≤ p) : readBit X₁ p = false := by
      rw [hX₁_read, List.getD_eq_getElem?_getD, List.getElem?_eq_none, Option.getD_none]
      have hlen : (evalCode interpretation false (encA a) (redC n).code.1).length = z n := by
        simp [z, n]
      change z n + 1 ≤ p at hp
      omega
    have hX₁_out (j : Fin (2 * M n + 1)) :
        readBit X₁ ((redC n).code.2.getD j.val 0) =
          if j.val < M n then y.getD j.val false else decide (L₀ = j.val - M n) := by
      rw [hX₁_read]
      have hev := (redC n).eval_ofList_eq_evalOutput (encA a) j
      have htake : (encA a ++ List.replicate n false).take n = encA a := by
        rw [List.take_left' (by simp [n])]
      rw [htake] at hev
      change evalOutput (encA a) (redC n).code.1 ((redC n).code.2.getD j.val 0) = _
      rw [← hev]
      exact hredEval a j
    have hX₂_read (p : ℕ) :
        readBit X₂ p =
          if ∃ L < M n + 1, ∃ j < L, p = base n + L * W n + j then
            readBit X₁ ((redC n).code.2.getD ((p - base n) % W n) 0)
          else readBit X₁ p :=
      readBit_classicalRun_redCopyCodes (fun j hj => by
        have := hred_out_lt n j (by omega); dsimp only [base]; omega)
        (hM_le_W n) (hW_pos n) (by dsimp only [N, totalW, ans]; omega) X₁ hX₁_high p
    have hX₂_low (p : ℕ) (hp : p < base n) : readBit X₂ p = readBit X₁ p := by
      rw [hX₂_read, ite_eq_right]
      rintro ⟨L, _, j, _, rfl⟩
      omega
    have hX₂_ans : readBit X₂ (ans n) = false := by
      rw [hX₂_read, ite_eq_right, hX₁_high _ (by dsimp only [ans]; omega)]
      rintro ⟨L, hL, j, hj, h⟩
      have hmul : (L + 1) * W n ≤ (M n + 1) * W n := Nat.mul_le_mul_right (W n) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have hMW := hM_le_W n
      dsimp only [ans] at h
      omega
    let blkEmb (L : Fin (M n + 1)) : Fin (F.width L.val) ↪ Fin N :=
      blockEmb (base n + L.val * W n) (by
        have hfw := hFwidth_le_W n L.val L.isLt
        have hmul : (L.val + 1) * W n ≤ (M n + 1) * W n :=
          Nat.mul_le_mul_right (W n) (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        dsimp only [N, totalW, ans]
        omega)
    let allEmb : (Σ L : Fin (M n + 1), Fin (F.width L.val)) ↪ Fin N :=
      { toFun := fun p => blkEmb p.1 p.2
        inj' := fun p₁ p₂ h => by
          have hv : base n + p₁.1.val * W n + p₁.2.val = base n + p₂.1.val * W n + p₂.2.val := by
            have := congrArg Fin.val h
            simp only [blkEmb, blockEmb_apply_val] at this
            omega
          have h1 : p₁.2.val < W n := lt_of_lt_of_le p₁.2.isLt (hFwidth_le_W n p₁.1.val p₁.1.isLt)
          have h2 : p₂.2.val < W n := lt_of_lt_of_le p₂.2.isLt (hFwidth_le_W n p₂.1.val p₂.1.isLt)
          have hsub : p₁.2.val + p₁.1.val * W n = p₂.2.val + p₂.1.val * W n := by omega
          have hdiv := congrArg (· / W n) hsub
          rw [Nat.add_mul_div_right _ _ (hW_pos n), Nat.add_mul_div_right _ _ (hW_pos n),
            Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2] at hdiv
          have hL : p₁.1 = p₂.1 := Fin.ext (by omega)
          rcases p₁ with ⟨L₁, i₁⟩
          rcases p₂ with ⟨L₂, i₂⟩
          dsimp only at hL hv
          subst hL
          have hi : i₁.val = i₂.val := by omega
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hi)) }
    have hX₂_blkL₀ : X₂ ∘ blkEmb ⟨L₀, hL₀⟩ = inputState (F.width L₀) y := by
      funext i
      rw [Function.comp_apply, ← readBit_fin X₂ (blkEmb ⟨L₀, hL₀⟩ i)]
      have hval : (blkEmb ⟨L₀, hL₀⟩ i : ℕ) = base n + L₀ * W n + i.val := by
        simp [blkEmb, blockEmb_apply_val]; omega
      rw [hval, hX₂_read]
      by_cases hi : i.val < L₀
      · rw [ite_eq_left ⟨L₀, hL₀, i.val, hi, rfl⟩]
        have hmod : (base n + L₀ * W n + i.val - base n) % W n = i.val := by
          have hMW := hM_le_W n
          rw [show base n + L₀ * W n + i.val - base n = i.val + L₀ * W n by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have hltM : i.val < M n := by omega
        have hout := hX₁_out ⟨i.val, by omega⟩
        rw [ite_eq_left hltM] at hout
        exact hout
      · rw [ite_eq_right, hX₁_high _ (by omega), inputState,
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        rintro ⟨L, hL, j, hj, heq⟩
        have hsub : L₀ * W n + i.val = L * W n + j := by omega
        have hiW : i.val < W n := lt_of_lt_of_le i.isLt (hFwidth_le_W n L₀ hL₀)
        have hjW : j < W n := by have := hM_le_W n; omega
        have hdiv := congrArg (· / W n) hsub
        rw [show L₀ * W n + i.val = i.val + L₀ * W n by omega,
          show L * W n + j = j + L * W n by omega,
          Nat.add_mul_div_right _ _ (hW_pos n), Nat.add_mul_div_right _ _ (hW_pos n),
          Nat.div_eq_of_lt hiW, Nat.div_eq_of_lt hjW] at hdiv
        have hLL : L = L₀ := by omega
        subst hLL
        omega
    let blocks : List (Σ m, (Fin m ↪ Fin N) × Circuit m) :=
      (List.finRange (M n + 1)).map fun L =>
        ⟨F.width L.val, blkEmb L, Circuit.ofCodes (F.width L.val) (F.gates L.val)⟩
    have hblocks_eq :
        Circuit.ofCodes N (redParCodes F (M n) (base n) (W n)) =
          blocks.flatMap fun b => Circuit.mapWires b.2.1 b.2.2 := by
      rw [redParCodes, Circuit.ofCodes_flatMap, ← List.map_coe_finRange_eq_range,
        List.flatMap_map, List.flatMap_map]
      congr 1 with L : 1
      have hboundL : base n + L.val * W n + F.width L.val ≤ N := by
        have hfw := hFwidth_le_W n L.val L.isLt
        have hmul : (L.val + 1) * W n ≤ (M n + 1) * W n :=
          Nat.mul_le_mul_right (W n) (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        change base n + L.val * W n + F.width L.val ≤ base n + (M n + 1) * W n + 1
        omega
      exact Circuit.ofCodes_map_shift hboundL (F.wellFormed L.val)
    have hblocks_disj :
        blocks.Pairwise fun b₁ b₂ => ∀ i₁ i₂, b₁.2.1 i₁ ≠ b₂.2.1 i₂ := by
      rw [List.pairwise_map]
      refine (List.nodup_finRange _).imp fun {L₁ L₂} hne i₁ i₂ h => hne ?_
      exact congrArg Sigma.fst (allEmb.injective (show allEmb ⟨L₁, i₁⟩ = allEmb ⟨L₂, i₂⟩ from h))
    let amp (L : Fin (M n + 1)) (z : Fin (F.width L.val) → Bool) : ℂ :=
      (Circuit.eval (Circuit.ofCodes (F.width L.val) (F.gates L.val))
        (ket (X₂ ∘ blkEmb L))).ofLp z
    have hamp (Y : Fin N → Bool) :
        (Circuit.eval (Circuit.ofCodes N (redParCodes F (M n) (base n) (W n)))
          (ket X₂)).ofLp Y =
          if AgreeOff allEmb Y X₂ then
            ∏ L : Fin (M n + 1), amp L (Y ∘ blkEmb L)
          else 0 := by
      rw [Circuit.eval_ket_apply, hblocks_eq, matrix_flatMap_hetero blocks hblocks_disj]
      have hcond : (∀ j : Fin N, (∀ b ∈ blocks, ∀ i, b.2.1 i ≠ j) → Y j = X₂ j) ↔
          AgreeOff allEmb Y X₂ := by
        simp only [blocks, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
          forall_apply_eq_imp_iff, AgreeOff, Sigma.forall]
        rfl
      rw [if_congr hcond rfl rfl]
      split_ifs
      · simp only [blocks, List.map_map, ← Fin.prod_univ_def, Function.comp_apply, amp,
          Circuit.eval_ket_apply]
      · rfl
    change Cslib.Quantum.acceptProb N (gates n) (encA a) =
      Cslib.Quantum.acceptProb (F.width L₀) (F.gates L₀) y
    unfold Cslib.Quantum.acceptProb
    dsimp only [gates]
    rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.ofCodes_append,
      Circuit.run, Quantum.Circuit.eval_append, Quantum.Circuit.eval_append,
      Quantum.Circuit.eval_append,
      Circuit.eval_ofCodes_ket hrev_cl, ← hX₁def, Circuit.eval_ofCodes_ket hcopy_cl, ← hX₂def,
      Circuit.measureProb_eval_ofCodes (IsClassical.append.mpr ⟨hmux_cl, hswap_cl⟩)]
    have hnorm (Y : Fin N → Bool) :
        ‖(if AgreeOff allEmb Y X₂ then ∏ L : Fin (M n + 1), amp L (Y ∘ blkEmb L) else 0)‖ ^ 2 =
          if AgreeOff allEmb Y X₂ then ∏ L : Fin (M n + 1), ‖amp L (Y ∘ blkEmb L)‖ ^ 2 else 0 := by
      split_ifs <;> simp [norm_prod, ← Finset.prod_pow]
    simp only [hamp, hnorm]
    have hacc_cond (Y : Fin N → Bool) (hY : AgreeOff allEmb Y X₂) :
        classicalRun (redMuxCodes (M n) (base n) (W n) (ans n) (redC n).code.2 ++
            GateCode.swapCodes (ans n)) Y ∈ accepting N ↔
          (Y ∘ blkEmb ⟨L₀, hL₀⟩) ⟨0, F.width_pos L₀⟩ = true := by
      have hYlow (p : ℕ) (hp : p < base n) : readBit Y p = readBit X₂ p := by
        have hpN : p < N := by dsimp only [N, totalW, ans]; omega
        rw [readBit_of_lt Y hpN, readBit_of_lt X₂ hpN]
        refine hY ⟨p, hpN⟩ fun q hq => ?_
        have hval : (q.2 : ℕ) + (base n + q.1.val * W n) = p := by
          have h1 : (blkEmb q.1 q.2 : ℕ) = p := congrArg Fin.val hq
          rwa [show (blkEmb q.1 q.2 : ℕ) = q.2 + (base n + q.1.val * W n) from
            blockEmb_apply_val _ _ _] at h1
        omega
      have hYans : readBit Y (ans n) = false := by
        have hansN : ans n < N := by dsimp only [N, totalW]; omega
        rw [readBit_of_lt Y hansN, ← hX₂_ans, readBit_of_lt X₂ hansN]
        refine hY ⟨ans n, hansN⟩ fun q hq => ?_
        have hv : (q.2 : ℕ) + (base n + q.1.val * W n) = ans n := by
          have h1 : (blkEmb q.1 q.2 : ℕ) = ans n := congrArg Fin.val hq
          rwa [show (blkEmb q.1 q.2 : ℕ) = q.2 + (base n + q.1.val * W n) from
            blockEmb_apply_val _ _ _] at h1
        have hfw := hFwidth_le_W n q.1.val q.1.isLt
        have hmul : (q.1.val + 1) * W n ≤ (M n + 1) * W n :=
          Nat.mul_le_mul_right (W n) (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        dsimp only [ans] at hv
        omega
      have hYlen (L : ℕ) (hL : L < M n + 1) :
          readBit Y ((redC n).code.2.getD (M n + L) 0) = decide (L = L₀) := by
        have hlt : (redC n).code.2.getD (M n + L) 0 < base n := by
          have := hred_out_lt n (M n + L) (by omega); dsimp only [base]; omega
        rw [hYlow _ hlt, hX₂_low _ hlt]
        have hout := hX₁_out ⟨M n + L, by omega⟩
        dsimp only at hout
        rw [ite_eq_right (by omega), show M n + L - M n = L by omega] at hout
        rw [hout]
        exact decide_eq_decide.mpr eq_comm
      have h0 : 0 < N := by dsimp only [N, totalW]; omega
      rw [mem_accepting h0, ← readBit_fin
        (classicalRun (redMuxCodes (M n) (base n) (W n) (ans n) (redC n).code.2 ++
          GateCode.swapCodes (ans n)) Y) ⟨0, h0⟩]
      change readBit _ 0 = true ↔ _
      rw [classicalRun_append,
        GateCode.readBit_classicalRun_swapCodes
          (by change 0 < (z n + 1) + (M n + 1) * W n; omega)
          (by change ans n < ans n + 1; omega),
        readBit_classicalRun_redMuxCodes (fun L hL => by
          have := hred_out_lt n (M n + L) (by omega); change _ < z n + 1; omega)
          (hW_pos n) le_rfl (by change ans n < ans n + 1; omega) Y hYans hL₀ hYlen]
      rw [Function.comp_apply, ← readBit_fin Y (blkEmb ⟨L₀, hL₀⟩ ⟨0, F.width_pos L₀⟩)]
      simp [blkEmb, blockEmb_apply_val]
    have hstep1 :
        (∑ Y : Fin N → Bool,
          if classicalRun (redMuxCodes (M n) (base n) (W n) (ans n) (redC n).code.2 ++
              GateCode.swapCodes (ans n)) Y ∈ accepting N then
            if AgreeOff allEmb Y X₂ then ∏ L, ‖amp L (Y ∘ blkEmb L)‖ ^ 2 else 0
          else 0) =
        ∑ Y : Fin N → Bool,
          if AgreeOff allEmb Y X₂ then
            (if (Y ∘ allEmb) ⟨⟨L₀, hL₀⟩, ⟨0, F.width_pos L₀⟩⟩ = true then 1 else 0) *
              ∏ L : Fin (M n + 1), ‖amp L (fun i => (Y ∘ allEmb) ⟨L, i⟩)‖ ^ 2
          else 0 := by
      refine Finset.sum_congr rfl fun Y _ => ?_
      by_cases hY : AgreeOff allEmb Y X₂
      · rw [ite_eq_left hY, ite_eq_left hY]
        simp only [hacc_cond Y hY]
        change (if (Y ∘ blkEmb ⟨L₀, hL₀⟩) ⟨0, F.width_pos L₀⟩ = true then
            ∏ L, ‖amp L (Y ∘ blkEmb L)‖ ^ 2 else 0) =
          (if (Y ∘ blkEmb ⟨L₀, hL₀⟩) ⟨0, F.width_pos L₀⟩ = true then 1 else 0) *
            ∏ L, ‖amp L (Y ∘ blkEmb L)‖ ^ 2
        split_ifs <;> simp
      · simp [hY]
    rw [hstep1, sum_agreeOff_comp allEmb X₂ (fun u =>
      (if u ⟨⟨L₀, hL₀⟩, ⟨0, F.width_pos L₀⟩⟩ = true then 1 else 0) *
        ∏ L : Fin (M n + 1), ‖amp L (fun i => u ⟨L, i⟩)‖ ^ 2)]
    let eCur := Equiv.piCurry (fun (L : Fin (M n + 1)) (i : Fin (F.width L.val)) => Bool)
    have hcur :
        (∑ z : (Σ L : Fin (M n + 1), Fin (F.width L.val)) → Bool,
          (if z ⟨⟨L₀, hL₀⟩, ⟨0, F.width_pos L₀⟩⟩ = true then (1 : ℝ) else 0) *
            ∏ L : Fin (M n + 1), ‖amp L (fun i => z ⟨L, i⟩)‖ ^ 2) =
        ∑ u : (L : Fin (M n + 1)) → (Fin (F.width L.val) → Bool),
          (if u ⟨L₀, hL₀⟩ ⟨0, F.width_pos L₀⟩ = true then (1 : ℝ) else 0) *
            ∏ L : Fin (M n + 1), ‖amp L (u L)‖ ^ 2 :=
      Fintype.sum_equiv eCur _ _ fun _ => rfl
    rw [hcur]
    let factor (L : Fin (M n + 1)) (z : Fin (F.width L.val) → Bool) : ℝ :=
      (if L = ⟨L₀, hL₀⟩ then (if z ⟨0, F.width_pos L.val⟩ = true then 1 else 0) else 1) *
        ‖amp L z‖ ^ 2
    have hfac_prod (u : (L : Fin (M n + 1)) → (Fin (F.width L.val) → Bool)) :
        (if u ⟨L₀, hL₀⟩ ⟨0, F.width_pos L₀⟩ = true then (1 : ℝ) else 0) *
            ∏ L : Fin (M n + 1), ‖amp L (u L)‖ ^ 2 =
          ∏ L : Fin (M n + 1), factor L (u L) := by
      simp only [factor, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single ⟨L₀, hL₀⟩]
      · simp
      · intro L _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hfac_prod]
    rw [← Fintype.prod_sum]
    rw [Finset.prod_eq_single ⟨L₀, hL₀⟩]
    · simp only [factor, ite_true, ite_mul, one_mul, zero_mul]
      rw [measureProb, ← Finset.univ_inter (accepting (F.width L₀)), ← Finset.sum_ite_mem]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hmem : z ∈ accepting (F.width L₀) ↔ z ⟨0, F.width_pos L₀⟩ = true :=
        mem_accepting (F.width_pos L₀)
      rw [if_congr hmem.symm rfl rfl]
      simp only [amp, hX₂_blkL₀, Circuit.run]
    · intro L _ hne
      simp only [factor, ite_eq_right hne, one_mul]
      have hunit : ∑ z : Fin (F.width L.val) → Bool, ‖amp L z‖ ^ 2 = 1 := by
        have hrun := measureProb_univ
          (Circuit.eval (Circuit.ofCodes (F.width L.val) (F.gates L.val)) (ket (X₂ ∘ blkEmb L)))
        rw [Circuit.norm_eval, norm_ket, one_pow] at hrun
        simpa only [measureProb, amp] using hrun
      exact hunit
    · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · intro ha
    rw [hacc]
    exact (hF (f a)).1 ((hiff a).mp ha)
  · intro ha
    rw [hacc]
    exact (hF (f a)).2 (fun hfB => ha ((hiff a).mpr hfB))

/-- **`PromiseBQP` is closed under deterministic polynomial-time promise reductions.** -/
theorem promise_polyTimeReducible_mem_PromiseBQP {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β}
    (hred : PromiseProblem.PolyTimeReducible encA encB X Y) (hY : Y ∈ PromiseBQP encB) :
    X ∈ PromiseBQP encA := by
  rw [mem_PromiseBQP, mem_promiseClass] at hY ⊢
  obtain ⟨B, hB, hyes, hno⟩ := hY
  obtain ⟨A, hAyes, hAno, hAB⟩ := hred.exists_polyTimeReducible hyes hno
  exact ⟨A, polyTimeReducible_mem_BQP hAB hB, hAyes, hAno⟩

/-- If an `NP`-hard promise problem lies in `PromiseBQP`, then `NP enc ⊆ BQP enc` for every
encoding `enc` (`main.tex:160`, `main.tex:666`, `main.tex:726`). -/
theorem npHard_NP_subset_BQP_of_mem_PromiseBQP {β : Type} {encB : β ↪ List Bool}
    {Y : PromiseProblem β} (hY : PromiseProblem.NPHard encB Y) (hBQP : Y ∈ PromiseBQP encB)
    {α : Type} (enc : α ↪ List Bool) :
    NP enc ⊆ BQP enc := by
  intro A hA
  have hred : PromiseProblem.PolyTimeReducible enc encB (PromiseProblem.ofSet A) Y :=
    (PromiseProblem.npHard_iff_hardUnder.mp hY) enc A hA
  have hmem : PromiseProblem.ofSet A ∈ PromiseBQP enc :=
    promise_polyTimeReducible_mem_PromiseBQP hred hBQP
  exact ofSet_mem_promiseClass.mp (mem_PromiseBQP.mp hmem)

end Papers.arxiv_2606_19545
