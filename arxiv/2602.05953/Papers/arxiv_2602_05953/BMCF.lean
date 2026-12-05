module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamya Alif, Raian Tasnim Saoda, Sumaiya
   Afrin, Md. Rawha Siddiqi Riad, Md. Tanzeem Rahat, Md Manzurul Hasan, "Competitive Analysis of
   Online Facility Assignment Algorithms on Discrete Grid Graphs: Performance Bounds and
   Remediation Strategies", arXiv:2602.05953, https://arxiv.org/abs/2602.05953. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.MinCostFlow
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2602_05953.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Batching + Min-Cost Flow (BMCF) Algorithm, MCF Equivalence, and Worked Example

This module formalizes Sections 5.1–5.4 (`main.tex:283-454`) of `arXiv:2602.05953`:

- **Algorithm 1 (`alg:bmcf`, `main.tex:301-333`)**: buffering requests into batches under
  parameters `(B, τ)` via `bufferBatches`, and committing a within-batch minimum-cost feasible
  capacitated assignment for each batch (`BMCFExecution`, `BMCFExecution.IsAlg1Execution`).
- **Min-Cost Flow formulation (`main.tex:335-358`)**: constructed directly on the canonical
  upstream `Cslib.Algorithms.Lean.MaxFlow.Network` and `CostNetwork` carriers, proving:
  - exact bijection/cost-preservation between feasible capacitated batch assignments and integral
    `s`-`t` flows of value `m = |U|`;
  - equivalence `isOptimalForCap_iff_bmcfFlow_isMinCostOfValue` with
    `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.IsMinCostOfValue`;
  - soundness of solving each batch via `Cslib.Algorithms.Lean.MaxFlow.minCostMaxFlow`.
- **Worked `3 × 3` numeric example and explicit flow table (`main.tex:362-453`)**: exact
  distance table, optimality of `φ = (f_A, f_A, f_B)` with total cost `4`, strict suboptimality
  (`≥ 6`) of any feasible assignment sending `u₃ ↦ f_A`, and certification of the explicit flow
  table as a minimum-cost maximum `s`-`t` flow.
-/

public section

namespace Papers.arxiv_2602_05953

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Algorithm 1 (`alg:bmcf`, `main.tex:301-333`): Buffering and Batch Executions -/

/-- A grid request arriving at a discrete timestamp `time` (`main.tex:320-324`). -/
@[ext]
structure TimedRequest (r c : ℕ) where
  /-- Grid location of the arriving request. -/
  loc : Fin r × Fin c
  /-- Arrival timestamp. -/
  time : ℕ

/-- Oldest arrival timestamp in a nonempty buffer `q` (with fallback `t` for an empty buffer). -/
def oldestTime {r c : ℕ} (q : List (TimedRequest r c)) (t : ℕ) : ℕ :=
  q.foldl (fun acc x => min acc x.time) t

/-- Recursive buffering loop implementing lines 321–330 of Algorithm 1 (`alg:bmcf`).
At each incoming request `(u, t)`, enqueue it into `q`; if `|q'| ≥ B` or `t - min_{t' ∈ q'} t' ≥ τ`,
freeze `q'` as the next batch and clear the queue. When `flushEnd = true`, any nonempty leftover
queue at end-of-stream is committed as a final batch. -/
def bufferBatchesAux {r c : ℕ} (B τ : ℕ) (flushEnd : Bool) :
    List (TimedRequest r c) → List (TimedRequest r c) → List (List (Fin r × Fin c))
  | q, [] =>
    if flushEnd && !q.isEmpty then [q.map TimedRequest.loc] else []
  | q, req :: rest =>
    let q' := q ++ [req]
    let oldest := oldestTime q' req.time
    if B ≤ q'.length ∨ τ ≤ req.time - oldest then
      q'.map TimedRequest.loc :: bufferBatchesAux B τ flushEnd [] rest
    else
      bufferBatchesAux B τ flushEnd q' rest

/-- Batches produced by Algorithm 1 (`alg:bmcf`, `main.tex:317-333`) with batch size `B` and delay
budget `τ` on timed request stream `reqs`. -/
def bufferBatches {r c : ℕ} (B τ : ℕ) (flushEnd : Bool)
    (reqs : List (TimedRequest r c)) : List (List (Fin r × Fin c)) :=
  bufferBatchesAux B τ flushEnd [] reqs

/-- Evaluation of `oldestTime` on the empty buffer. -/
theorem oldestTime_nil {r c : ℕ} (t : ℕ) :
    oldestTime (r := r) (c := c) [] t = t := by rfl

/-- Evaluation of `oldestTime` on a cons buffer. -/
theorem oldestTime_cons {r c : ℕ} (x : TimedRequest r c) (xs : List (TimedRequest r c)) (t : ℕ) :
    oldestTime (x :: xs) t = oldestTime xs (min t x.time) := by rfl

/-- Evaluation of `bufferBatchesAux` at end-of-stream. -/
theorem bufferBatchesAux_nil {r c : ℕ} (B τ : ℕ) (flushEnd : Bool)
    (q : List (TimedRequest r c)) :
    bufferBatchesAux B τ flushEnd q [] =
      if flushEnd && !q.isEmpty then [q.map TimedRequest.loc] else [] := by rfl

/-- Single-step evaluation of `bufferBatchesAux` on a nonempty remaining stream. -/
theorem bufferBatchesAux_cons {r c : ℕ} (B τ : ℕ) (flushEnd : Bool)
    (q : List (TimedRequest r c)) (req : TimedRequest r c) (rest : List (TimedRequest r c)) :
    bufferBatchesAux B τ flushEnd q (req :: rest) =
      let q' := q ++ [req]
      let oldest := oldestTime q' req.time
      if B ≤ q'.length ∨ τ ≤ req.time - oldest then
        q'.map TimedRequest.loc :: bufferBatchesAux B τ flushEnd [] rest
      else
        bufferBatchesAux B τ flushEnd q' rest := by rfl

/-- Evaluation of `bufferBatches` in terms of `bufferBatchesAux`. -/
theorem bufferBatches_eq {r c : ℕ} (B τ : ℕ) (flushEnd : Bool)
    (reqs : List (TimedRequest r c)) :
    bufferBatches B τ flushEnd reqs = bufferBatchesAux B τ flushEnd [] reqs := by rfl

private theorem bufferBatchesAux_flatten_prefix {r c : ℕ} (B τ : ℕ) (flushEnd : Bool) :
    ∀ (q rest : List (TimedRequest r c)),
      (bufferBatchesAux B τ flushEnd q rest).flatten <+:
        (q ++ rest).map TimedRequest.loc
  | q, [] => by
    simp only [bufferBatchesAux, List.append_nil]
    split_ifs
    · simp
    · exact List.nil_prefix
  | q, req :: rest => by
    simp only [bufferBatchesAux]
    split_ifs
    · have ih := bufferBatchesAux_flatten_prefix B τ flushEnd [] rest
      simp only [List.nil_append] at ih
      simp only [List.flatten_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.singleton_append]
      exact List.prefix_append_right_inj _ |>.mpr (by simpa [List.append_assoc] using ih)
    · have ih := bufferBatchesAux_flatten_prefix B τ flushEnd (q ++ [req]) rest
      simpa [List.append_assoc] using ih

/-- The concatenated requests committed by Algorithm 1 form a prefix of the incoming request
stream. -/
theorem bufferBatches_flatten_prefix {r c : ℕ} (B τ : ℕ) (flushEnd : Bool)
    (reqs : List (TimedRequest r c)) :
    (bufferBatches B τ flushEnd reqs).flatten <+: reqs.map TimedRequest.loc := by
  simpa [bufferBatches] using bufferBatchesAux_flatten_prefix B τ flushEnd [] reqs

private theorem bufferBatchesAux_flatten_eq_of_flushEnd {r c : ℕ} (B τ : ℕ) :
    ∀ (q rest : List (TimedRequest r c)),
      (bufferBatchesAux B τ true q rest).flatten = (q ++ rest).map TimedRequest.loc
  | q, [] => by
    cases q with
    | nil => simp [bufferBatchesAux]
    | cons x xs => simp [bufferBatchesAux]
  | q, req :: rest => by
    simp only [bufferBatchesAux]
    split_ifs
    · have ih := bufferBatchesAux_flatten_eq_of_flushEnd B τ [] rest
      simp only [List.nil_append] at ih
      simp [ih, List.append_assoc]
    · have ih := bufferBatchesAux_flatten_eq_of_flushEnd B τ (q ++ [req]) rest
      simpa [List.append_assoc] using ih

/-- When end-of-stream flushing is enabled, Algorithm 1 commits every request in exact arrival
order. -/
theorem bufferBatches_flatten_eq_of_flushEnd {r c : ℕ} (B τ : ℕ)
    (reqs : List (TimedRequest r c)) :
    (bufferBatches B τ true reqs).flatten = reqs.map TimedRequest.loc := by
  simpa [bufferBatches] using bufferBatchesAux_flatten_eq_of_flushEnd B τ [] reqs

/-- A valid execution of BMCF on OFA instance `inst` over `m` consecutive batches
(`main.tex:312-314`, `main.tex:336-341`): each batch `j` is assigned via a within-batch optimal
feasible capacitated assignment under the remaining capacities left by earlier batches. -/
structure BMCFExecution {r c k : ℕ} (inst : OFAInstance r c k) (m : ℕ) where
  /-- Size of each batch `j : Fin m`. -/
  batchLen : Fin m → ℕ
  /-- Requests in each batch `j : Fin m`. -/
  batchReq : ∀ j : Fin m, Fin (batchLen j) → Fin r × Fin c
  /-- Remaining capacity profile before batch `j` (and after all batches at `Fin.last m`). -/
  remCap : Fin (m + 1) → Fin k → ℕ
  /-- Initial remaining capacity equals `inst.cap`. -/
  remCap_zero : remCap 0 = inst.cap
  /-- Committed assignment for each batch `j : Fin m`. -/
  assign : ∀ j : Fin m, Fin (batchLen j) → Fin k
  /-- Every batch assignment is optimal among feasible assignments for `remCap j`. -/
  assign_optimal : ∀ j : Fin m,
    inst.IsOptimalForCap (remCap j.castSucc) (batchReq j) (assign j)
  /-- Remaining capacity update after committing batch `j`. -/
  remCap_succ : ∀ (j : Fin m) (f : Fin k),
    remCap j.succ f = remCap j.castSucc f - OFAInstance.assignCount (assign j) f

namespace BMCFExecution

variable {r c k m : ℕ} {inst : OFAInstance r c k}

/-- Total number of committed requests across all `m` batches. -/
def totalReqs (exec : BMCFExecution inst m) : ℕ :=
  ∑ j : Fin m, exec.batchLen j

/-- Sum formula for `totalReqs`. -/
theorem totalReqs_eq_sum (exec : BMCFExecution inst m) :
    exec.totalReqs = ∑ j : Fin m, exec.batchLen j := by rfl

/-- Total cost incurred by BMCF across all `m` batches (`main.tex:142`, `main.tex:338`). -/
def totalCost (exec : BMCFExecution inst m) : ℕ :=
  ∑ j : Fin m, inst.assignmentCost (exec.batchReq j) (exec.assign j)

/-- Sum formula for `totalCost`. -/
theorem totalCost_eq_sum (exec : BMCFExecution inst m) :
    exec.totalCost = ∑ j : Fin m, inst.assignmentCost (exec.batchReq j) (exec.assign j) := by rfl

/-- Canonical equivalence between `Σ j : Fin m, Fin (exec.batchLen j)` and
`Fin exec.totalReqs`. -/
def indexEquiv (exec : BMCFExecution inst m) :
    (Σ j : Fin m, Fin (exec.batchLen j)) ≃ Fin exec.totalReqs :=
  finSigmaFinEquiv

/-- Flattened sequence of all committed requests across the `m` batches. -/
def requestSeq (exec : BMCFExecution inst m) : Fin exec.totalReqs → Fin r × Fin c :=
  fun idx => let p := exec.indexEquiv.symm idx; exec.batchReq p.1 p.2

/-- Combined assignment across all committed requests induced by `exec`. -/
def combinedAssign (exec : BMCFExecution inst m) : Fin exec.totalReqs → Fin k :=
  fun idx => let p := exec.indexEquiv.symm idx; exec.assign p.1 p.2

/-- Evaluation of `requestSeq` on `indexEquiv ⟨j, i⟩`. -/
@[simp] theorem requestSeq_indexEquiv (exec : BMCFExecution inst m) (j : Fin m)
    (i : Fin (exec.batchLen j)) :
    exec.requestSeq (exec.indexEquiv ⟨j, i⟩) = exec.batchReq j i := by
  simp only [requestSeq]
  generalize hq : exec.indexEquiv.symm (exec.indexEquiv ⟨j, i⟩) = q
  have h : q = ⟨j, i⟩ := hq ▸ Equiv.symm_apply_apply _ _
  subst h
  rfl

/-- Evaluation of `combinedAssign` on `indexEquiv ⟨j, i⟩`. -/
@[simp] theorem combinedAssign_indexEquiv (exec : BMCFExecution inst m) (j : Fin m)
    (i : Fin (exec.batchLen j)) :
    exec.combinedAssign (exec.indexEquiv ⟨j, i⟩) = exec.assign j i := by
  simp only [combinedAssign]
  generalize hq : exec.indexEquiv.symm (exec.indexEquiv ⟨j, i⟩) = q
  have h : q = ⟨j, i⟩ := hq ▸ Equiv.symm_apply_apply _ _
  subst h
  rfl

/-- The batch list represented by `exec`. -/
def batchesAsList (exec : BMCFExecution inst m) : List (List (Fin r × Fin c)) :=
  List.ofFn fun j : Fin m => List.ofFn (exec.batchReq j)

/-- Remaining-capacity conservation at every prefix `t : Fin (m + 1)`. -/
theorem remCap_add_prefix_assignCount (exec : BMCFExecution inst m) :
    ∀ (t : ℕ) (ht : t ≤ m) (f : Fin k),
      exec.remCap ⟨t, by omega⟩ f +
        ∑ j : Fin m, (if j.val < t then OFAInstance.assignCount (exec.assign j) f else 0) =
      inst.cap f
  | 0, _, f => by
    simp [exec.remCap_zero]
  | t + 1, ht, f => by
    have ih := exec.remCap_add_prefix_assignCount t (by omega) f
    let jt : Fin m := ⟨t, by omega⟩
    have hsucc := exec.remCap_succ jt f
    have hfeas : OFAInstance.assignCount (exec.assign jt) f ≤ exec.remCap jt.castSucc f :=
      (OFAInstance.isFeasibleForCap_iff).mp
        ((OFAInstance.isOptimalForCap_iff inst).mp (exec.assign_optimal jt)).1 f
    have hsum_split :
        ∑ j : Fin m, (if j.val < t + 1 then OFAInstance.assignCount (exec.assign j) f else 0) =
          (∑ j : Fin m, (if j.val < t then OFAInstance.assignCount (exec.assign j) f else 0)) +
            OFAInstance.assignCount (exec.assign jt) f := by
      have hpoint : ∀ j : Fin m,
          (if j.val < t + 1 then OFAInstance.assignCount (exec.assign j) f else 0) =
            (if j.val < t then OFAInstance.assignCount (exec.assign j) f else 0) +
              (if j = jt then OFAInstance.assignCount (exec.assign jt) f else 0) := by
        intro j
        by_cases hjeq : j = jt
        · subst hjeq
          simp [jt]
        · have hjne : j.val ≠ t := fun h => hjeq (Fin.ext h)
          have hlt : (j.val < t + 1) ↔ (j.val < t) := by omega
          simp [hjeq, hlt]
      simp_rw [hpoint, Finset.sum_add_distrib]
      simp
    have hjt_succ : jt.succ = ⟨t + 1, by omega⟩ := rfl
    have hjt_cast : jt.castSucc = ⟨t, by omega⟩ := rfl
    rw [← hjt_succ, hsucc, hjt_cast, hsum_split]
    rw [hjt_cast] at hfeas
    omega

/-- Remaining capacity is nonincreasing across batches. -/
theorem remCap_antitone (exec : BMCFExecution inst m) {a b : Fin (m + 1)}
    (hab : a ≤ b) (f : Fin k) :
    exec.remCap b f ≤ exec.remCap a f := by
  have ha := exec.remCap_add_prefix_assignCount a.val (by omega) f
  have hb := exec.remCap_add_prefix_assignCount b.val (by omega) f
  have ha_eq : (⟨a.val, by omega⟩ : Fin (m + 1)) = a := Fin.ext rfl
  have hb_eq : (⟨b.val, by omega⟩ : Fin (m + 1)) = b := Fin.ext rfl
  rw [ha_eq] at ha
  rw [hb_eq] at hb
  have hle :
      ∑ j : Fin m, (if j.val < a.val then OFAInstance.assignCount (exec.assign j) f else 0) ≤
        ∑ j : Fin m, (if j.val < b.val then OFAInstance.assignCount (exec.assign j) f else 0) :=
    Finset.sum_le_sum fun j _ => by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (lt_of_lt_of_le h1 hab) h2
      · exact Nat.zero_le _
      · exact le_rfl
  omega

/-- Combined assignment counts equal the sum of per-batch assignment counts. -/
theorem assignCount_combinedAssign (exec : BMCFExecution inst m) (f : Fin k) :
    OFAInstance.assignCount exec.combinedAssign f =
      ∑ j : Fin m, OFAInstance.assignCount (exec.assign j) f := by
  classical
  rw [OFAInstance.assignCount_eq_card_filter, Finset.card_filter]
  rw [← Equiv.sum_comp exec.indexEquiv]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [OFAInstance.assignCount_eq_card_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [exec.combinedAssign_indexEquiv]

/-- Final remaining capacity plus combined assignment count equals initial capacity. -/
theorem remCap_last_add_assignCount (exec : BMCFExecution inst m) (f : Fin k) :
    exec.remCap (Fin.last m) f + OFAInstance.assignCount exec.combinedAssign f = inst.cap f := by
  have h := exec.remCap_add_prefix_assignCount m le_rfl f
  rw [exec.assignCount_combinedAssign]
  have hfin : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [hfin] at h
  have hall :
      ∑ j : Fin m, (if j.val < m then OFAInstance.assignCount (exec.assign j) f else 0) =
        ∑ j : Fin m, OFAInstance.assignCount (exec.assign j) f :=
    Finset.sum_congr rfl fun j _ => by simp [j.isLt]
  rw [hall] at h
  exact h

/-- The combined assignment of any valid BMCF execution is capacity-feasible for `inst`. -/
theorem combinedAssign_feasible (exec : BMCFExecution inst m) :
    inst.IsFeasibleAssignment exec.combinedAssign := by
  rw [OFAInstance.isFeasibleAssignment_iff]
  intro f
  have h := exec.remCap_last_add_assignCount f
  omega

/-- Total committed requests never exceed total facility capacity. -/
theorem totalReqs_le_sum_cap (exec : BMCFExecution inst m) :
    exec.totalReqs ≤ ∑ f : Fin k, inst.cap f :=
  OFAInstance.le_sum_cap_of_feasible
    ((inst.isFeasibleAssignment_iff_isFeasibleForCap).mp exec.combinedAssign_feasible)

/-- Total BMCF cost equals the assignment cost of `exec.combinedAssign` on `exec.requestSeq`. -/
theorem totalCost_eq_assignmentCost (exec : BMCFExecution inst m) :
    exec.totalCost = inst.assignmentCost exec.requestSeq exec.combinedAssign := by
  rw [totalCost, OFAInstance.assignmentCost_eq_sum]
  rw [← Equiv.sum_comp exec.indexEquiv, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [OFAInstance.assignmentCost_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [exec.requestSeq_indexEquiv, exec.combinedAssign_indexEquiv]

/-- `exec` is a valid Algorithm-1 BMCF execution for parameters `(B, τ)` on timed request stream
`reqs` when its batch sequence equals `bufferBatches B τ flushEnd reqs` (`main.tex:317-333`). -/
def IsAlg1Execution (B τ : ℕ) (flushEnd : Bool)
    (reqs : List (TimedRequest r c)) (exec : BMCFExecution inst m) : Prop :=
  exec.batchesAsList = bufferBatches B τ flushEnd reqs

/-- List-of-lists formula for `batchesAsList`. -/
theorem batchesAsList_eq (exec : BMCFExecution inst m) :
    exec.batchesAsList = List.ofFn fun j : Fin m => List.ofFn (exec.batchReq j) := by rfl

/-- Characterization of `IsAlg1Execution`. -/
theorem isAlg1Execution_iff (B τ : ℕ) (flushEnd : Bool)
    (reqs : List (TimedRequest r c)) (exec : BMCFExecution inst m) :
    exec.IsAlg1Execution B τ flushEnd reqs ↔
      exec.batchesAsList = bufferBatches B τ flushEnd reqs := by rfl

/-- If every request in every batch equals `v`, then `exec.requestSeq` is identically `v`. -/
theorem requestSeq_eq_const (exec : BMCFExecution inst m) {v : Fin r × Fin c}
    (h : ∀ (j : Fin m) (i : Fin (exec.batchLen j)), exec.batchReq j i = v)
    (idx : Fin exec.totalReqs) :
    exec.requestSeq idx = v := by
  simp only [requestSeq]
  exact h _ _

/-- Flattening `exec.batchesAsList` yields the exact list `List.ofFn exec.requestSeq`. -/
theorem batchesAsList_flatten_eq (exec : BMCFExecution inst m) :
    exec.batchesAsList.flatten = List.ofFn exec.requestSeq := by
  have hlen : (List.ofFn fun j : Fin m => List.ofFn (exec.batchReq j)).flatten.length =
      exec.totalReqs := by
    rw [List.length_flatten, List.map_ofFn]
    simp only [Function.comp_def, List.length_ofFn, List.sum_ofFn, totalReqs]
  have hget :
      ∀ (n : ℕ) (L : Fin n → ℕ) (f : ∀ j : Fin n, Fin (L j) → Fin r × Fin c)
        (idx : ℕ) (hidx : idx < ∑ j : Fin n, L j),
        (List.ofFn fun j : Fin n => List.ofFn (f j)).flatten[idx]'(by
          rw [List.length_flatten, List.map_ofFn]
          simpa [Function.comp_def, List.length_ofFn, List.sum_ofFn] using hidx) =
          let p := finSigmaFinEquiv.symm ⟨idx, hidx⟩
          f p.1 p.2 := by
    intro n
    induction n with
    | zero =>
      intro L f idx hidx
      simp at hidx
    | succ n ih =>
      intro L f idx hidx
      simp only [List.ofFn_succ, List.flatten_cons]
      by_cases hlt : idx < L 0
      · rw [List.getElem_append_left (by simpa [List.length_ofFn] using hlt), List.getElem_ofFn]
        have hp : finSigmaFinEquiv.symm (⟨idx, hidx⟩ : Fin (∑ j : Fin (n + 1), L j)) =
            ⟨0, ⟨idx, hlt⟩⟩ := by
          apply finSigmaFinEquiv.injective
          rw [Equiv.apply_symm_apply]
          ext
          simp [finSigmaFinEquiv_apply]
        rw [hp]
      · have hge : L 0 ≤ idx := Nat.le_of_not_lt hlt
        have hidx' : idx - L 0 < ∑ j : Fin n, L j.succ := by
          rw [Fin.sum_univ_succ] at hidx
          omega
        rw [List.getElem_append_right (by simpa [List.length_ofFn] using hge)]
        simp only [List.length_ofFn]
        rw [ih (fun j => L j.succ) (fun j => f j.succ) (idx - L 0) hidx']
        set q := finSigmaFinEquiv.symm (⟨idx - L 0, hidx'⟩ : Fin (∑ j : Fin n, L j.succ))
        have hp : finSigmaFinEquiv.symm (⟨idx, hidx⟩ : Fin (∑ j : Fin (n + 1), L j)) =
            ⟨q.1.succ, q.2⟩ := by
          apply finSigmaFinEquiv.injective
          rw [Equiv.apply_symm_apply]
          have hqval : (finSigmaFinEquiv q : ℕ) = idx - L 0 :=
            congrArg Fin.val (Equiv.apply_symm_apply finSigmaFinEquiv ⟨idx - L 0, hidx'⟩)
          rw [finSigmaFinEquiv_apply] at hqval
          ext
          rw [finSigmaFinEquiv_apply]
          have hsum :
              (∑ i : Fin (q.1.succ : ℕ), L (Fin.castLE q.1.succ.isLt.le i)) =
                L 0 + ∑ i : Fin q.1.val, L (Fin.castLE q.1.isLt.le i).succ := by
            change ∑ i : Fin (q.1.val + 1), L (Fin.castLE q.1.succ.isLt.le i) = _
            rw [Fin.sum_univ_succ]
            rfl
          change idx = (∑ i : Fin (q.1.succ : ℕ), L (Fin.castLE q.1.succ.isLt.le i)) + q.2.val
          rw [hsum]
          omega
        rw [hp]
  refine List.ext_getElem (by rw [batchesAsList, hlen, List.length_ofFn]) fun idx h1 h2 => ?_
  rw [List.getElem_ofFn]
  have h1' : idx < exec.totalReqs := by rwa [batchesAsList, hlen] at h1
  exact hget m exec.batchLen exec.batchReq idx h1'

end BMCFExecution

/-! ### Min-Cost Flow Formulation (`main.tex:335-358`) via `Cslib.Algorithms.Lean.MaxFlow` -/

/-- Vertex type of the BMCF min-cost flow network for a batch of `m` requests and `k` facilities:
source `s`, request nodes `u ∈ U`, facility nodes `f ∈ F`, and sink `t` (`main.tex:345-350`). -/
inductive BMCFNode (m k : ℕ) where
  /-- Source node `s`. -/
  | source : BMCFNode m k
  /-- Request node `u_i` for `i : Fin m`. -/
  | req : Fin m → BMCFNode m k
  /-- Facility node `f_j` for `j : Fin k`. -/
  | fac : Fin k → BMCFNode m k
  /-- Sink node `t`. -/
  | sink : BMCFNode m k
  deriving @[expose] DecidableEq

/-- Canonical equivalence `BMCFNode m k ≃ Unit ⊕ Fin m ⊕ Fin k ⊕ Unit`. -/
def bmcfNodeEquivSum (m k : ℕ) : BMCFNode m k ≃ Unit ⊕ (Fin m ⊕ (Fin k ⊕ Unit)) where
  toFun
    | .source => Sum.inl ()
    | .req i => Sum.inr (Sum.inl i)
    | .fac f => Sum.inr (Sum.inr (Sum.inl f))
    | .sink => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl () => .source
    | Sum.inr (Sum.inl i) => .req i
    | Sum.inr (Sum.inr (Sum.inl f)) => .fac f
    | Sum.inr (Sum.inr (Sum.inr ())) => .sink
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | (i | (f | ⟨⟩)) <;> rfl

instance instFintypeBMCFNode (m k : ℕ) : Fintype (BMCFNode m k) :=
  Fintype.ofEquiv _ (bmcfNodeEquivSum m k).symm

/-- Canonical equivalence `BMCFNode m k ≃ Fin (1 + (m + (k + 1)))` for invoking
`minCostMaxFlow`. -/
def bmcfNodeEquivFin (m k : ℕ) : BMCFNode m k ≃ Fin (1 + (m + (k + 1))) :=
  let e1 : Fin k ⊕ Unit ≃ Fin (k + 1) :=
    ((Equiv.refl (Fin k)).sumCongr (Equiv.punitEquivPUnit.trans finOneEquiv.symm)).trans
      finSumFinEquiv
  let e2 : Fin m ⊕ (Fin k ⊕ Unit) ≃ Fin (m + (k + 1)) :=
    ((Equiv.refl (Fin m)).sumCongr e1).trans finSumFinEquiv
  let e3 : Unit ⊕ (Fin m ⊕ (Fin k ⊕ Unit)) ≃ Fin (1 + (m + (k + 1))) :=
    ((Equiv.punitEquivPUnit.trans finOneEquiv.symm).sumCongr e2).trans finSumFinEquiv
  (bmcfNodeEquivSum m k).trans e3

/-- Sum decomposition over `BMCFNode m k`. -/
theorem sum_bmcfNode {m k : ℕ} {M : Type*} [AddCommMonoid M] (g : BMCFNode m k → M) :
    ∑ v : BMCFNode m k, g v =
      g .source + (∑ i : Fin m, g (.req i)) + (∑ f : Fin k, g (.fac f)) + g .sink := by
  rw [← Equiv.sum_comp (bmcfNodeEquivSum m k).symm]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, bmcfNodeEquivSum, Equiv.coe_fn_symm_mk]
  ac_rfl

/-- The directed `s`-`t` flow network for a single BMCF batch of size `m` under remaining
capacities `rem : Fin k → ℕ` (`main.tex:344-357`), using `Cslib.Algorithms.Lean.MaxFlow.Network`:
- `(s → u_i)` has capacity `1`;
- `(u_i → f)` has capacity `1` when `rem f > 0` (and `0` otherwise);
- `(f → t)` has capacity `rem f`. -/
@[expose] def bmcfNetwork {k : ℕ} (m : ℕ) (rem : Fin k → ℕ) : Network (BMCFNode m k) where
  cap
    | .source, .req _ => 1
    | .req _, .fac f => if 0 < rem f then 1 else 0
    | .fac f, .sink => rem f
    | _, _ => 0
  s := .source
  t := .sink

/-- Per-unit arc costs of the BMCF flow network (`main.tex:351-356`):
- `(u_i → f)` has cost `d(u_i, f)`;
- all other arcs (`(s → u_i)`, `(f → t)`, and non-edges) have cost `0`. -/
@[expose] def bmcfArcCost {r c k m : ℕ} (inst : OFAInstance r c k)
    (U : Fin m → Fin r × Fin c) : BMCFNode m k → BMCFNode m k → ℤ
  | .req i, .fac f => (manhattanDist (U i) (inst.loc f) : ℤ)
  | _, _ => 0

/-- Every feasible flow on `bmcfNetwork m rem` has value at most `m`. -/
theorem bmcfNetwork_flow_value_le {k m : ℕ} (rem : Fin k → ℕ)
    (fl : (bmcfNetwork m rem).Flow) :
    fl.value ≤ (m : ℤ) := by
  have hle := fl.value_le_source_outCap
  have hcut : (bmcfNetwork m rem).cutCapacity {.source} = m := by
    simp only [Network.cutCapacity, Finset.sum_singleton]
    have hsplit :
        ∑ v ∈ Finset.univ \ ({BMCFNode.source} : Finset (BMCFNode m k)),
            (bmcfNetwork m rem).cap .source v =
          (∑ v : BMCFNode m k, (bmcfNetwork m rem).cap .source v) -
            (bmcfNetwork m rem).cap .source .source := by
      have hadd := Finset.add_sum_erase Finset.univ
        (fun v : BMCFNode m k => (bmcfNetwork m rem).cap .source v)
        (Finset.mem_univ BMCFNode.source)
      rw [Finset.sdiff_singleton_eq_erase]
      omega
    rw [hsplit, sum_bmcfNode]
    simp [bmcfNetwork]
  change fl.value ≤ ((bmcfNetwork m rem).cutCapacity {.source} : ℤ) at hle
  rw [hcut] at hle
  exact hle

/-- Construct the canonical integral `s`-`t` flow on `bmcfNetwork m rem` corresponding to a
capacity-feasible batch assignment `φ : Fin m → Fin k` (`main.tex:357`). -/
def bmcfFlowOfAssignment {k m : ℕ} (rem : Fin k → ℕ) (φ : Fin m → Fin k)
    (hφ : OFAInstance.IsFeasibleForCap rem φ) : (bmcfNetwork m rem).Flow where
  toFun
    | .source, .req _ => 1
    | .req i, .fac f => if φ i = f then 1 else 0
    | .fac f, .sink => OFAInstance.assignCount φ f
    | _, _ => 0
  le_cap u v := by
    cases u <;> cases v <;> simp only [bmcfNetwork]
    all_goals try exact Nat.zero_le _
    · exact le_rfl
    · rename_i i f
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        have hcnt : 1 ≤ OFAInstance.assignCount φ f := by
          rw [OFAInstance.assignCount_eq_card_filter]
          exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
        have hle := (OFAInstance.isFeasibleForCap_iff).mp hφ f
        omega
      · exact Nat.zero_le _
      · exact le_rfl
    · exact (OFAInstance.isFeasibleForCap_iff).mp hφ _
  conserve v hvs hvt := by
    cases v with
    | source => exact absurd rfl hvs
    | sink => exact absurd rfl hvt
    | req i =>
      rw [sum_bmcfNode, sum_bmcfNode]
      simp
    | fac f =>
      rw [sum_bmcfNode, sum_bmcfNode]
      dsimp only
      rw [OFAInstance.assignCount_eq_card_filter, Finset.card_filter]
      simp

/-- `bmcfFlowOfAssignment` sends exactly `m` units of flow from `s` to `t`. -/
theorem bmcfFlowOfAssignment_value {k m : ℕ} (rem : Fin k → ℕ) (φ : Fin m → Fin k)
    (hφ : OFAInstance.IsFeasibleForCap rem φ) :
    (bmcfFlowOfAssignment rem φ hφ).value = (m : ℤ) := by
  simp only [Network.Flow.value, Network.Flow.netOut, bmcfNetwork]
  rw [sum_bmcfNode, sum_bmcfNode]
  simp [bmcfFlowOfAssignment]

/-- `bmcfFlowOfAssignment` is always a maximum `s`-`t` flow on `bmcfNetwork m rem`. -/
theorem bmcfFlowOfAssignment_isMaxFlow {k m : ℕ} (rem : Fin k → ℕ) (φ : Fin m → Fin k)
    (hφ : OFAInstance.IsFeasibleForCap rem φ) :
    (bmcfFlowOfAssignment rem φ hφ).IsMaxFlow := by
  intro g
  rw [bmcfFlowOfAssignment_value]
  exact bmcfNetwork_flow_value_le rem g

/-- The flow cost of `bmcfFlowOfAssignment` equals the batch assignment cost `∑ i, d(U i, φ i)`. -/
theorem bmcfFlowOfAssignment_flowCost {r c k m : ℕ} (inst : OFAInstance r c k)
    (U : Fin m → Fin r × Fin c) (rem : Fin k → ℕ) (φ : Fin m → Fin k)
    (hφ : OFAInstance.IsFeasibleForCap rem φ) :
    (bmcfFlowOfAssignment rem φ hφ).flowCost (bmcfArcCost inst U) =
      (inst.assignmentCost U φ : ℤ) := by
  simp only [Network.Flow.flowCost, nsmul_eq_mul, OFAInstance.assignmentCost_eq_sum]
  rw [sum_bmcfNode]
  have hsrc : ∑ v : BMCFNode m k,
      (bmcfFlowOfAssignment rem φ hφ .source v : ℤ) * bmcfArcCost inst U .source v = 0 := by
    rw [sum_bmcfNode]; simp [bmcfArcCost]
  have hfac : ∑ f : Fin k, ∑ v : BMCFNode m k,
      (bmcfFlowOfAssignment rem φ hφ (.fac f) v : ℤ) * bmcfArcCost inst U (.fac f) v = 0 := by
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [sum_bmcfNode]; simp [bmcfArcCost]
  have hsnk : ∑ v : BMCFNode m k,
      (bmcfFlowOfAssignment rem φ hφ .sink v : ℤ) * bmcfArcCost inst U .sink v = 0 := by
    rw [sum_bmcfNode]; simp [bmcfArcCost]
  have hreq : ∑ i : Fin m, ∑ v : BMCFNode m k,
      (bmcfFlowOfAssignment rem φ hφ (.req i) v : ℤ) * bmcfArcCost inst U (.req i) v =
      ∑ i : Fin m, (manhattanDist (U i) (inst.loc (φ i)) : ℤ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_bmcfNode]
    simp [bmcfFlowOfAssignment, bmcfArcCost]
  simp only [Nat.cast_sum, hsrc, hfac, hsnk, hreq, zero_add, add_zero]

private theorem bmcfFlow_zero_of_cap_zero {k m : ℕ} {rem : Fin k → ℕ}
    (fl : (bmcfNetwork m rem).Flow) {u v : BMCFNode m k}
    (hcap : (bmcfNetwork m rem).cap u v = 0) : fl u v = 0 := by
  have hle := fl.le_cap u v
  omega

/-- Every integral `s`-`t` flow `fl` of value `m` on `bmcfNetwork m rem` induces a capacity-feasible
batch assignment `φ : Fin m → Fin k` with identical total cost (`main.tex:357`). -/
theorem exists_assignment_of_bmcfFlow {r c k m : ℕ} (inst : OFAInstance r c k)
    (U : Fin m → Fin r × Fin c) (rem : Fin k → ℕ)
    (fl : (bmcfNetwork m rem).Flow) (hval : fl.value = (m : ℤ)) :
    ∃ φ : Fin m → Fin k,
      OFAInstance.IsFeasibleForCap rem φ ∧
      (∀ i f, fl (.req i) (.fac f) = if φ i = f then 1 else 0) ∧
      (inst.assignmentCost U φ : ℤ) = fl.flowCost (bmcfArcCost inst U) := by
  have hsrc_in : ∑ u : BMCFNode m k, (fl u .source : ℤ) = 0 := by
    rw [sum_bmcfNode]
    have h0 : fl .source .source = 0 := bmcfFlow_zero_of_cap_zero fl rfl
    have h1 : ∀ i : Fin m, fl (.req i) .source = 0 := fun i => bmcfFlow_zero_of_cap_zero fl rfl
    have h2 : ∀ f : Fin k, fl (.fac f) .source = 0 := fun f => bmcfFlow_zero_of_cap_zero fl rfl
    have h3 : fl .sink .source = 0 := bmcfFlow_zero_of_cap_zero fl rfl
    simp [h0, h1, h2, h3]
  have hsrc_sum : ∑ i : Fin m, fl .source (.req i) = m := by
    simp only [Network.Flow.value, Network.Flow.netOut, bmcfNetwork] at hval
    rw [hsrc_in, sub_zero, sum_bmcfNode] at hval
    have h0 : fl .source .source = 0 := bmcfFlow_zero_of_cap_zero fl rfl
    have h2 : ∀ f : Fin k, fl .source (.fac f) = 0 := fun f => bmcfFlow_zero_of_cap_zero fl rfl
    have h3 : fl .source .sink = 0 := bmcfFlow_zero_of_cap_zero fl rfl
    simp only [h0, h2, h3, Nat.cast_zero, Finset.sum_const_zero, zero_add, add_zero] at hval
    rw [← Nat.cast_sum] at hval
    exact Int.ofNat.inj hval
  have hsrc_req : ∀ i : Fin m, fl .source (.req i) = 1 := by
    intro i
    have hle : ∀ j : Fin m, fl .source (.req j) ≤ 1 := fun j => fl.le_cap .source (.req j)
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin m => fl .source (.req j))
      (Finset.mem_univ i)
    have hrest : ∑ j ∈ Finset.univ.erase i, fl .source (.req j) ≤ m - 1 := by
      calc ∑ j ∈ Finset.univ.erase i, fl .source (.req j)
          ≤ ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun j _ => hle j
        _ = (Finset.univ.erase i).card := by simp
        _ = m - 1 := by simp [Finset.card_erase_of_mem]
    have hi_le := hle i
    have hm_pos : 1 ≤ m := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    omega
  have hreq_out : ∀ i : Fin m, ∑ f : Fin k, fl (.req i) (.fac f) = 1 := by
    intro i
    have hcons := fl.conserve (.req i) (by simp [bmcfNetwork]) (by simp [bmcfNetwork])
    rw [sum_bmcfNode, sum_bmcfNode] at hcons
    have hi1 : ∀ j : Fin m, fl (.req j) (.req i) = 0 := fun j => bmcfFlow_zero_of_cap_zero fl rfl
    have hi2 : ∀ f : Fin k, fl (.fac f) (.req i) = 0 := fun f => bmcfFlow_zero_of_cap_zero fl rfl
    have hi3 : fl .sink (.req i) = 0 := bmcfFlow_zero_of_cap_zero fl rfl
    have ho0 : fl (.req i) .source = 0 := bmcfFlow_zero_of_cap_zero fl rfl
    have ho1 : ∀ j : Fin m, fl (.req i) (.req j) = 0 := fun j => bmcfFlow_zero_of_cap_zero fl rfl
    have ho3 : fl (.req i) .sink = 0 := bmcfFlow_zero_of_cap_zero fl rfl
    simp only [hsrc_req i, hi1, hi2, hi3, ho0, ho1, ho3, Finset.sum_const_zero, add_zero,
      zero_add] at hcons
    exact hcons.symm
  have hex_uniq : ∀ i : Fin m, ∃ f : Fin k,
      fl (.req i) (.fac f) = 1 ∧ ∀ g : Fin k, g ≠ f → fl (.req i) (.fac g) = 0 := by
    intro i
    have hsum1 := hreq_out i
    have hex : ∃ f : Fin k, 0 < fl (.req i) (.fac f) := by
      by_contra hall
      push Not at hall
      have h0 : ∑ f : Fin k, fl (.req i) (.fac f) = 0 :=
        Finset.sum_eq_zero fun f _ => Nat.eq_zero_of_le_zero (hall f)
      omega
    obtain ⟨f, hf⟩ := hex
    have hsplit := Finset.add_sum_erase Finset.univ (fun g : Fin k => fl (.req i) (.fac g))
      (Finset.mem_univ f)
    have hf1 : fl (.req i) (.fac f) = 1 := by omega
    have hrest0 : ∑ g ∈ Finset.univ.erase f, fl (.req i) (.fac g) = 0 := by omega
    refine ⟨f, hf1, fun g hgf => ?_⟩
    exact (Finset.sum_eq_zero_iff.mp hrest0) g (Finset.mem_erase.mpr ⟨hgf, Finset.mem_univ _⟩)
  choose φ hφ_one hφ_zero using hex_uniq
  have hentry : ∀ i f, fl (.req i) (.fac f) = if φ i = f then 1 else 0 := by
    intro i f
    by_cases h : φ i = f
    · subst h; simp [hφ_one i]
    · simp [h, hφ_zero i f (Ne.symm h)]
  have hfeas : OFAInstance.IsFeasibleForCap rem φ := by
    rw [OFAInstance.isFeasibleForCap_iff]
    intro f
    have hcons := fl.conserve (.fac f) (by simp [bmcfNetwork]) (by simp [bmcfNetwork])
    rw [sum_bmcfNode, sum_bmcfNode] at hcons
    have hi0 : fl .source (.fac f) = 0 := bmcfFlow_zero_of_cap_zero fl rfl
    have hi2 : ∀ g : Fin k, fl (.fac g) (.fac f) = 0 := fun g => bmcfFlow_zero_of_cap_zero fl rfl
    have hi3 : fl .sink (.fac f) = 0 := bmcfFlow_zero_of_cap_zero fl rfl
    have ho0 : fl (.fac f) .source = 0 := bmcfFlow_zero_of_cap_zero fl rfl
    have ho1 : ∀ i : Fin m, fl (.fac f) (.req i) = 0 := fun i => bmcfFlow_zero_of_cap_zero fl rfl
    have ho2 : ∀ g : Fin k, fl (.fac f) (.fac g) = 0 := fun g => bmcfFlow_zero_of_cap_zero fl rfl
    simp only [hi0, hi2, hi3, ho0, ho1, ho2, Finset.sum_const_zero, zero_add, add_zero] at hcons
    have hcnt : OFAInstance.assignCount φ f = ∑ i : Fin m, fl (.req i) (.fac f) := by
      rw [OFAInstance.assignCount_eq_card_filter, Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ => (hentry i f).symm
    rw [hcnt, hcons]
    exact fl.le_cap (.fac f) .sink
  have hcost : (inst.assignmentCost U φ : ℤ) = fl.flowCost (bmcfArcCost inst U) := by
    simp only [Network.Flow.flowCost, nsmul_eq_mul, OFAInstance.assignmentCost_eq_sum]
    rw [sum_bmcfNode]
    have hsrc : ∑ v : BMCFNode m k, (fl .source v : ℤ) * bmcfArcCost inst U .source v = 0 := by
      rw [sum_bmcfNode]; simp [bmcfArcCost]
    have hfac : ∑ f : Fin k, ∑ v : BMCFNode m k,
        (fl (.fac f) v : ℤ) * bmcfArcCost inst U (.fac f) v = 0 := by
      refine Finset.sum_eq_zero fun f _ => ?_
      rw [sum_bmcfNode]; simp [bmcfArcCost]
    have hsnk : ∑ v : BMCFNode m k, (fl .sink v : ℤ) * bmcfArcCost inst U .sink v = 0 := by
      rw [sum_bmcfNode]; simp [bmcfArcCost]
    have hreq : ∑ i : Fin m, ∑ v : BMCFNode m k,
        (fl (.req i) v : ℤ) * bmcfArcCost inst U (.req i) v =
        ∑ i : Fin m, (manhattanDist (U i) (inst.loc (φ i)) : ℤ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_bmcfNode]
      simp [bmcfArcCost, hentry i]
    simp only [Nat.cast_sum, hsrc, hfac, hsnk, hreq, zero_add, add_zero]
  exact ⟨φ, hfeas, hentry, hcost⟩

/-- **Exact MCF–Assignment Optimality Equivalence** (`main.tex:335-358`): a feasible batch
assignment `φ : Fin m → Fin k` is within-batch optimal for remaining capacities `rem` if and only
if its associated flow `bmcfFlowOfAssignment rem φ hφ` is a minimum-cost `s`-`t` flow of value
`m` in `bmcfNetwork m rem` under arc costs `bmcfArcCost inst U`. -/
theorem isOptimalForCap_iff_bmcfFlow_isMinCostOfValue {r c k m : ℕ}
    (inst : OFAInstance r c k) (U : Fin m → Fin r × Fin c) (rem : Fin k → ℕ)
    (φ : Fin m → Fin k) (hφ : OFAInstance.IsFeasibleForCap rem φ) :
    inst.IsOptimalForCap rem U φ ↔
      (bmcfFlowOfAssignment rem φ hφ).IsMinCostOfValue (bmcfArcCost inst U) := by
  rw [inst.isOptimalForCap_iff]
  constructor
  · rintro ⟨_, hmin⟩ g hg
    rw [bmcfFlowOfAssignment_value] at hg
    obtain ⟨ψ, hψ_feas, _, hψ_cost⟩ := exists_assignment_of_bmcfFlow inst U rem g hg
    rw [bmcfFlowOfAssignment_flowCost, ← hψ_cost]
    exact Nat.cast_le.mpr (hmin ψ hψ_feas)
  · intro hmin
    refine ⟨hφ, fun ψ hψ => ?_⟩
    have hle := hmin (bmcfFlowOfAssignment rem ψ hψ)
      (by rw [bmcfFlowOfAssignment_value, bmcfFlowOfAssignment_value])
    rw [bmcfFlowOfAssignment_flowCost, bmcfFlowOfAssignment_flowCost] at hle
    exact Nat.cast_le.mp hle

/-- Transport `bmcfNetwork m rem` to `Fin (1 + (m + (k + 1)))` along `bmcfNodeEquivFin m k` so
that `Cslib.Algorithms.Lean.MaxFlow.minCostMaxFlow` applies directly. -/
@[expose] def bmcfFinNetwork {k : ℕ} (m : ℕ) (rem : Fin k → ℕ) :
    Network (Fin (1 + (m + (k + 1)))) where
  cap u v := (bmcfNetwork m rem).cap ((bmcfNodeEquivFin m k).symm u) ((bmcfNodeEquivFin m k).symm v)
  s := bmcfNodeEquivFin m k .source
  t := bmcfNodeEquivFin m k .sink

/-- Transport `bmcfArcCost inst U` to `Fin (1 + (m + (k + 1)))`. -/
@[expose] def bmcfFinArcCost {r c k m : ℕ} (inst : OFAInstance r c k)
    (U : Fin m → Fin r × Fin c) (u v : Fin (1 + (m + (k + 1)))) : ℤ :=
  bmcfArcCost inst U ((bmcfNodeEquivFin m k).symm u) ((bmcfNodeEquivFin m k).symm v)

private def pullBackFlow {k m : ℕ} (rem : Fin k → ℕ) (fl : (bmcfFinNetwork m rem).Flow) :
    (bmcfNetwork m rem).Flow where
  toFun u v := fl (bmcfNodeEquivFin m k u) (bmcfNodeEquivFin m k v)
  le_cap u v := by
    simpa [bmcfFinNetwork] using fl.le_cap (bmcfNodeEquivFin m k u) (bmcfNodeEquivFin m k v)
  conserve v hvs hvt := by
    have hvs' : bmcfNodeEquivFin m k v ≠ (bmcfFinNetwork m rem).s :=
      fun h => hvs ((bmcfNodeEquivFin m k).injective h)
    have hvt' : bmcfNodeEquivFin m k v ≠ (bmcfFinNetwork m rem).t :=
      fun h => hvt ((bmcfNodeEquivFin m k).injective h)
    have hc := fl.conserve (bmcfNodeEquivFin m k v) hvs' hvt'
    have h1 : ∑ u : BMCFNode m k, fl (bmcfNodeEquivFin m k u) (bmcfNodeEquivFin m k v) =
        ∑ u, fl u (bmcfNodeEquivFin m k v) :=
      Equiv.sum_comp (bmcfNodeEquivFin m k) (fun u => fl u (bmcfNodeEquivFin m k v))
    have h2 : ∑ w : BMCFNode m k, fl (bmcfNodeEquivFin m k v) (bmcfNodeEquivFin m k w) =
        ∑ w, fl (bmcfNodeEquivFin m k v) w :=
      Equiv.sum_comp (bmcfNodeEquivFin m k) (fun w => fl (bmcfNodeEquivFin m k v) w)
    rw [h1, h2]
    exact hc

private def pushForwardFlow {k m : ℕ} (rem : Fin k → ℕ) (fl : (bmcfNetwork m rem).Flow) :
    (bmcfFinNetwork m rem).Flow where
  toFun u v := fl ((bmcfNodeEquivFin m k).symm u) ((bmcfNodeEquivFin m k).symm v)
  le_cap u v := fl.le_cap _ _
  conserve v hvs hvt := by
    have hvs' : (bmcfNodeEquivFin m k).symm v ≠ (bmcfNetwork m rem).s :=
      fun h => hvs (by rw [← (bmcfNodeEquivFin m k).apply_symm_apply v, h]; rfl)
    have hvt' : (bmcfNodeEquivFin m k).symm v ≠ (bmcfNetwork m rem).t :=
      fun h => hvt (by rw [← (bmcfNodeEquivFin m k).apply_symm_apply v, h]; rfl)
    have hc := fl.conserve ((bmcfNodeEquivFin m k).symm v) hvs' hvt'
    have h1 : ∑ u, fl ((bmcfNodeEquivFin m k).symm u) ((bmcfNodeEquivFin m k).symm v) =
        ∑ u, fl u ((bmcfNodeEquivFin m k).symm v) :=
      Equiv.sum_comp (bmcfNodeEquivFin m k).symm (fun u => fl u ((bmcfNodeEquivFin m k).symm v))
    have h2 : ∑ w, fl ((bmcfNodeEquivFin m k).symm v) ((bmcfNodeEquivFin m k).symm w) =
        ∑ w, fl ((bmcfNodeEquivFin m k).symm v) w :=
      Equiv.sum_comp (bmcfNodeEquivFin m k).symm (fun w => fl ((bmcfNodeEquivFin m k).symm v) w)
    rw [h1, h2]
    exact hc

/-- **Soundness of solving BMCF batches via `Cslib.Algorithms.Lean.MaxFlow.minCostMaxFlow`**
(`main.tex:335-358`): whenever `m ≤ ∑ f, rem f`, running `minCostMaxFlow` on
`(bmcfFinNetwork m rem, bmcfFinArcCost inst U)` produces a maximum flow of value `m` that
extracts an exact within-batch optimal feasible assignment `φ : Fin m → Fin k` with identical
cost. -/
theorem bmcfMinCostMaxFlow_yields_optimal {r c k m : ℕ} (inst : OFAInstance r c k)
    (U : Fin m → Fin r × Fin c) (rem : Fin k → ℕ) (hfeas : m ≤ ∑ f : Fin k, rem f) :
    let out := minCostMaxFlow (bmcfFinNetwork m rem) (bmcfFinArcCost inst U)
    out.flow.value = (m : ℤ) ∧
      ∃ φ : Fin m → Fin k,
        inst.IsOptimalForCap rem U φ ∧
        (inst.assignmentCost U φ : ℤ) = out.flow.flowCost (bmcfFinArcCost inst U) := by
  dsimp only
  set out := minCostMaxFlow (bmcfFinNetwork m rem) (bmcfFinArcCost inst U)
  obtain ⟨hmax, hmin_val, _, _⟩ :=
    minCostMaxFlow_correct (bmcfFinNetwork m rem) (bmcfFinArcCost inst U)
  obtain ⟨φ₀, hφ₀⟩ := (OFAInstance.exists_feasibleForCap_iff rem).mpr hfeas
  let fl₀ := pushForwardFlow rem (bmcfFlowOfAssignment rem φ₀ hφ₀)
  have hval_pull : ∀ g : (bmcfFinNetwork m rem).Flow, (pullBackFlow rem g).value = g.value := by
    intro g
    simp only [Network.Flow.value, Network.Flow.netOut, pullBackFlow, bmcfFinNetwork, bmcfNetwork]
    rw [← Equiv.sum_comp (bmcfNodeEquivFin m k).symm,
      ← Equiv.sum_comp (bmcfNodeEquivFin m k).symm]
    simp
  have hval_push : ∀ g : (bmcfNetwork m rem).Flow, (pushForwardFlow rem g).value = g.value := by
    intro g
    simp only [Network.Flow.value, Network.Flow.netOut, pushForwardFlow, bmcfFinNetwork,
      bmcfNetwork]
    rw [← Equiv.sum_comp (bmcfNodeEquivFin m k), ← Equiv.sum_comp (bmcfNodeEquivFin m k)]
    simp
  have hcost_pull : ∀ g : (bmcfFinNetwork m rem).Flow,
      (pullBackFlow rem g).flowCost (bmcfArcCost inst U) = g.flowCost (bmcfFinArcCost inst U) := by
    intro g
    simp only [Network.Flow.flowCost, pullBackFlow, bmcfFinArcCost]
    rw [← Equiv.sum_comp (bmcfNodeEquivFin m k).symm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Equiv.sum_comp (bmcfNodeEquivFin m k).symm]
    simp
  have hcost_push : ∀ g : (bmcfNetwork m rem).Flow,
      (pushForwardFlow rem g).flowCost (bmcfFinArcCost inst U) =
        g.flowCost (bmcfArcCost inst U) := by
    intro g
    simp only [Network.Flow.flowCost, pushForwardFlow, bmcfFinArcCost]
    rw [← Equiv.sum_comp (bmcfNodeEquivFin m k)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Equiv.sum_comp (bmcfNodeEquivFin m k)]
    simp
  have hfl₀_val : fl₀.value = (m : ℤ) := by
    rw [hval_push, bmcfFlowOfAssignment_value]
  have hout_val : out.flow.value = (m : ℤ) := by
    refine le_antisymm ?_ ?_
    · rw [← hval_pull out.flow]
      exact bmcfNetwork_flow_value_le rem (pullBackFlow rem out.flow)
    · rw [← hfl₀_val]
      exact hmax fl₀
  obtain ⟨φ, hφ_feas, _, hφ_cost⟩ :=
    exists_assignment_of_bmcfFlow inst U rem (pullBackFlow rem out.flow)
      (by rw [hval_pull, hout_val])
  rw [hcost_pull] at hφ_cost
  refine ⟨hout_val, φ, (inst.isOptimalForCap_iff).mpr ⟨hφ_feas, fun ψ hψ => ?_⟩, hφ_cost⟩
  have hle := hmin_val (pushForwardFlow rem (bmcfFlowOfAssignment rem ψ hψ))
    (by rw [hval_push, bmcfFlowOfAssignment_value, hout_val])
  rw [← hφ_cost, hcost_push, bmcfFlowOfAssignment_flowCost] at hle
  exact Nat.cast_le.mp hle

/-! ### Worked Numeric Example on a `3 × 3` Grid (`main.tex:362-453`) -/

/-- Facilities `f_A = (1, 1)` and `f_B = (3, 3)` (0-indexed `(0, 0)` and `(2, 2)`) with remaining
capacities `remcap(f_A) = 2`, `remcap(f_B) = 1` on the `3 × 3` grid (`main.tex:367-375`). -/
def workedExampleInstance : OFAInstance 3 3 2 where
  loc := ![(0, 0), (2, 2)]
  cap := ![2, 1]

/-- Buffered batch of three requests `u₁ = (1, 2)`, `u₂ = (2, 2)`, `u₃ = (3, 2)` (0-indexed
`(0, 1)`, `(1, 1)`, `(2, 1)`) (`main.tex:379-382`). -/
def workedExampleBatch : Fin 3 → Fin 3 × Fin 3 :=
  ![(0, 1), (1, 1), (2, 1)]

/-- Optimal within-batch assignment `φ(u₁) = f_A`, `φ(u₂) = f_A`, `φ(u₃) = f_B`
(`main.tex:399-401`). -/
def workedExampleAssign : Fin 3 → Fin 2 :=
  ![0, 0, 1]

/-- Exact distance table of the `3 × 3` worked example (`main.tex:385-391`):
`d(u₁, f_A) = 1`, `d(u₁, f_B) = 3`, `d(u₂, f_A) = 2`, `d(u₂, f_B) = 2`, `d(u₃, f_A) = 3`,
`d(u₃, f_B) = 1`. -/
theorem workedExample_distance_table :
    manhattanDist (workedExampleBatch 0) (workedExampleInstance.loc 0) = 1 ∧
    manhattanDist (workedExampleBatch 0) (workedExampleInstance.loc 1) = 3 ∧
    manhattanDist (workedExampleBatch 1) (workedExampleInstance.loc 0) = 2 ∧
    manhattanDist (workedExampleBatch 1) (workedExampleInstance.loc 1) = 2 ∧
    manhattanDist (workedExampleBatch 2) (workedExampleInstance.loc 0) = 3 ∧
    manhattanDist (workedExampleBatch 2) (workedExampleInstance.loc 1) = 1 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Feasibility of `workedExampleAssign` for remaining capacities `![2, 1]`. -/
theorem workedExampleAssign_feasible :
    OFAInstance.IsFeasibleForCap workedExampleInstance.cap workedExampleAssign := by
  rw [OFAInstance.isFeasibleForCap_iff]
  intro f
  rw [OFAInstance.assignCount_eq_card_filter]
  match f with
  | 0 => decide
  | 1 => decide

/-- **Worked `3 × 3` example optimality (`main.tex:398-406`)**:
1. `workedExampleAssign` has batch cost `1 + 2 + 1 = 4`;
2. it is within-batch optimal among all feasible assignments (`IsOptimalForCap`);
3. every feasible alternative that assigns `u₃ ↦ f_A` incurs cost at least `6 > 4`. -/
theorem workedExample_assignment_optimal :
    workedExampleInstance.assignmentCost workedExampleBatch workedExampleAssign = 4 ∧
      workedExampleInstance.IsOptimalForCap workedExampleInstance.cap workedExampleBatch
        workedExampleAssign ∧
      ∀ ψ : Fin 3 → Fin 2,
        OFAInstance.IsFeasibleForCap workedExampleInstance.cap ψ →
        ψ 2 = 0 →
        6 ≤ workedExampleInstance.assignmentCost workedExampleBatch ψ := by
  have hcost4 :
      workedExampleInstance.assignmentCost workedExampleBatch workedExampleAssign = 4 := by
    rw [OFAInstance.assignmentCost_eq_sum, Fin.sum_univ_three]
    decide
  have hge4 : ∀ ψ : Fin 3 → Fin 2,
      OFAInstance.IsFeasibleForCap workedExampleInstance.cap ψ →
      4 ≤ workedExampleInstance.assignmentCost workedExampleBatch ψ := by
    intro ψ _
    rw [OFAInstance.assignmentCost_eq_sum, Fin.sum_univ_three]
    have h0 : 1 ≤ manhattanDist (workedExampleBatch 0) (workedExampleInstance.loc (ψ 0)) := by
      match ψ 0 with | 0 => decide | 1 => decide
    have h1 : 2 ≤ manhattanDist (workedExampleBatch 1) (workedExampleInstance.loc (ψ 1)) := by
      match ψ 1 with | 0 => decide | 1 => decide
    have h2 : 1 ≤ manhattanDist (workedExampleBatch 2) (workedExampleInstance.loc (ψ 2)) := by
      match ψ 2 with | 0 => decide | 1 => decide
    omega
  have halt : ∀ ψ : Fin 3 → Fin 2,
      OFAInstance.IsFeasibleForCap workedExampleInstance.cap ψ →
      ψ 2 = 0 →
      6 ≤ workedExampleInstance.assignmentCost workedExampleBatch ψ := by
    intro ψ _ hψ2
    rw [OFAInstance.assignmentCost_eq_sum, Fin.sum_univ_three, hψ2]
    have h0 : 1 ≤ manhattanDist (workedExampleBatch 0) (workedExampleInstance.loc (ψ 0)) := by
      match ψ 0 with | 0 => decide | 1 => decide
    have h1 : 2 ≤ manhattanDist (workedExampleBatch 1) (workedExampleInstance.loc (ψ 1)) := by
      match ψ 1 with | 0 => decide | 1 => decide
    have h2 : manhattanDist (workedExampleBatch 2) (workedExampleInstance.loc 0) = 3 := by decide
    omega
  exact ⟨hcost4, (workedExampleInstance.isOptimalForCap_iff).mpr
    ⟨workedExampleAssign_feasible, fun ψ hψ => hcost4 ▸ hge4 ψ hψ⟩, halt⟩

/-- Explicit integral flow table from Section 5.4 (`main.tex:436-452`):
`(s → uᵢ) = 1`, `(u₁ → f_A) = 1`, `(u₂ → f_A) = 1`, `(u₃ → f_B) = 1`, `(f_A → t) = 2`,
`(f_B → t) = 1`. -/
def workedExampleExplicitFlow : (bmcfNetwork 3 workedExampleInstance.cap).Flow :=
  bmcfFlowOfAssignment workedExampleInstance.cap workedExampleAssign workedExampleAssign_feasible

/-- Verification of every arc entry, flow value `3`, total cost `4`, and minimum-cost flow
optimality (`IsMinCostOfValue`) for the explicit flow table (`main.tex:436-453`). -/
theorem workedExample_explicit_flow_optimal :
    workedExampleExplicitFlow .source (.req 0) = 1 ∧
    workedExampleExplicitFlow .source (.req 1) = 1 ∧
    workedExampleExplicitFlow .source (.req 2) = 1 ∧
    workedExampleExplicitFlow (.req 0) (.fac 0) = 1 ∧
    workedExampleExplicitFlow (.req 1) (.fac 0) = 1 ∧
    workedExampleExplicitFlow (.req 2) (.fac 1) = 1 ∧
    workedExampleExplicitFlow (.fac 0) .sink = 2 ∧
    workedExampleExplicitFlow (.fac 1) .sink = 1 ∧
    workedExampleExplicitFlow.value = 3 ∧
    workedExampleExplicitFlow.flowCost (bmcfArcCost workedExampleInstance workedExampleBatch) = 4 ∧
    workedExampleExplicitFlow.IsMaxFlow ∧
    workedExampleExplicitFlow.IsMinCostOfValue
      (bmcfArcCost workedExampleInstance workedExampleBatch) := by
  have hval : workedExampleExplicitFlow.value = 3 := by
    simpa [workedExampleExplicitFlow] using
      bmcfFlowOfAssignment_value workedExampleInstance.cap workedExampleAssign
        workedExampleAssign_feasible
  have hcost : workedExampleExplicitFlow.flowCost
      (bmcfArcCost workedExampleInstance workedExampleBatch) = 4 := by
    rw [workedExampleExplicitFlow, bmcfFlowOfAssignment_flowCost,
      workedExample_assignment_optimal.1]
    rfl
  have hmax : workedExampleExplicitFlow.IsMaxFlow :=
    bmcfFlowOfAssignment_isMaxFlow workedExampleInstance.cap workedExampleAssign
      workedExampleAssign_feasible
  have hmin : workedExampleExplicitFlow.IsMinCostOfValue
      (bmcfArcCost workedExampleInstance workedExampleBatch) :=
    (isOptimalForCap_iff_bmcfFlow_isMinCostOfValue workedExampleInstance workedExampleBatch
      workedExampleInstance.cap workedExampleAssign workedExampleAssign_feasible).mp
      workedExample_assignment_optimal.2.1
  have hf0 : workedExampleExplicitFlow (.fac 0) .sink = 2 := by
    change OFAInstance.assignCount workedExampleAssign 0 = 2
    rw [OFAInstance.assignCount_eq_card_filter]; decide
  have hf1 : workedExampleExplicitFlow (.fac 1) .sink = 1 := by
    change OFAInstance.assignCount workedExampleAssign 1 = 1
    rw [OFAInstance.assignCount_eq_card_filter]; decide
  exact ⟨rfl, rfl, rfl, by decide, by decide, by decide, hf0, hf1, hval, hcost, hmax, hmin⟩

end Papers.arxiv_2602_05953
