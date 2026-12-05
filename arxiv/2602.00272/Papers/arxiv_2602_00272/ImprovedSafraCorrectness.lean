module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wan Fokkink, Georgios Karlos, Andy S.
   Tatman, "A Fault-Tolerant Version of Safra's Termination Detection Algorithm",
   arXiv:2602.00272, https://arxiv.org/abs/2602.00272. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00272.ImprovedSafra
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Filter

/-!
# Correctness of the Improved Failure-Sensitive Safra Algorithm (Theorem 1)

This module proves **Theorem 1** (`main.tex:262`, proof `main.tex:264-269`) of Wan Fokkink,
Georgios Karlos, and Andy S. Tatman, *A Fault-Tolerant Version of Safra's Termination Detection
Algorithm* (`arXiv:2602.00272`): the improved failure-sensitive version of Safra's algorithm
(Algorithms 1–4) is a correct termination detection algorithm, satisfying both **Safety** and
**Liveness** under standard Lean axioms.

## Proof architecture

* **Safety** (`safra_safety`) is proved via a completely ghost-free single-step inductive invariant
  `SafraInv` over `safraLTS N`:
  1. Exact global message conservation `tok.count + ∑ i, count_i = |basicMsgs|`.
  2. Sequence-number window: `seq_i = k / N + (if i < p then 1 else 0)` where `k = ∑ i, seq_i`
     and `p = k mod N` is the token holder.
  3. Cutoff-horizon inequalities (`Φ` and `Ψ`) over every cutoff `c` dominating the token and local
     black horizons `H_t = k + ringDist p tok.black` and `H_i = seq_i * N + i + ringDist i black_i`.
     At announcement (`c = k`, `black_p' = p`, `tok.count + count_p = 0`), `Φ` rules out all
     in-flight messages with `sendProgress ≤ k` and forces excess `0`, whereupon `Ψ` rules out all
     active nodes and all remaining in-flight messages.
* **Liveness** (`safra_isTerminal_iff_announced_of_terminated`, `safra_terminated_drain_steps`,
  `safra_liveness_bounded`, `safra_liveness_all_maximal`) is proved via a strictly decreasing
  potential `safraDrainMeasure ≤ 2 * N + 1` on terminated configurations, showing deadlock-freedom
  until announcement and guaranteed detection within at most `2 * N + 1` steps under every schedule.
* We also formalize a concrete 3-node counterexample (`demirbas_arora_omission_counterexample`)
  confirming the remark at `main.tex:258` that omitting the second disjunct
  `j > i ∧ seq_m = seq_i` in `ReceiveBasicMessage` (as in `[DemAro00]`) permits premature
  termination detection.

## Main results

* `Papers.arxiv_2602_00272.safra_safety`: Safety of Algorithms 1–4.
* `Papers.arxiv_2602_00272.safra_isTerminal_iff_announced_of_terminated`,
  `Papers.arxiv_2602_00272.safra_terminated_drain_steps`,
  `Papers.arxiv_2602_00272.safra_liveness_bounded`,
  `Papers.arxiv_2602_00272.safra_liveness_all_maximal`: Liveness and bounded detection of
  Algorithms 1–4.
* `Papers.arxiv_2602_00272.improved_safra_correct`: Theorem 1 (`main.tex:262`), combining Safety
  and Liveness for every ring size `N ≥ 1` and every initial active node configuration `initActive`.
* `Papers.arxiv_2602_00272.demirbas_arora_omission_counterexample`: concrete 3-node false
  announcement when the `j > i ∧ seq_m = seq_i` disjunct is omitted (`main.tex:258`).
-/

public section

namespace Papers.arxiv_2602_00272

open Cslib

section InvariantDefs

variable {N : ℕ}

/-- Global token-forwarding step counter `k = ∑ i, seq_i`. -/
@[expose]
def SafraState.stepCount (s : SafraState N) : ℕ :=
  ∑ i : Fin N, (s.node i).seq

/-- Next token-visit progress index `seq_i * N + i` of node `i`. -/
@[expose]
def SafraState.nodeNext (s : SafraState N) (i : Fin N) : ℕ :=
  (s.node i).seq * N + i.val

/-- Local black horizon `nodeNext i + ringDist i black_i` of node `i`. -/
@[expose]
def SafraState.nodeHorizon (s : SafraState N) (i : Fin N) : ℕ :=
  s.nodeNext i + ringDist i (s.node i).black

/-- Token black horizon `stepCount + ringDist p tok.black` when the token targets `p`. -/
@[expose]
def SafraState.tokHorizon (s : SafraState N) (p : Fin N) (tok : SafraToken N) : ℕ :=
  s.stepCount + ringDist p tok.black

/-- Progress index `seq_m * N + src` at which the send of `m` is accounted for in the token. -/
@[expose]
def BasicMsg.sendProgress (m : BasicMsg N) : ℕ :=
  m.seq * N + m.src.val

theorem BasicMsg.sendProgress_eq (m : BasicMsg N) :
    m.sendProgress = m.seq * N + m.src.val := rfl

@[simp]
theorem BasicMsg.sendProgress_mk (src dst : Fin N) (seq : ℕ) :
    (BasicMsg.mk src dst seq).sendProgress = seq * N + src.val := rfl

/-- Token count plus the counters of all nodes whose next token visit is at or before cutoff `c`. -/
@[expose]
def SafraState.cutSum (s : SafraState N) (tok : SafraToken N) (c : ℕ) : ℤ :=
  tok.count + ∑ i ∈ Finset.univ.filter (fun i => s.nodeNext i ≤ c), (s.node i).count

/-- Cutoff excess `cutSum - |{m ∈ basicMsgs | m.sendProgress ≤ c}|`. -/
@[expose]
def SafraState.cutExcess (s : SafraState N) (tok : SafraToken N) (c : ℕ) : ℤ :=
  s.cutSum tok c - ((s.basicMsgs.filter (fun m => m.sendProgress ≤ c)).card : ℤ)

/-- Hypothesis asserting that cutoff `c` dominates the token horizon and every local black horizon
for nodes visited at or before `c`. -/
private def SafraCutValid (s : SafraState N) (p : Fin N) (tok : SafraToken N) (c : ℕ) : Prop :=
  s.tokHorizon p tok ≤ c ∧ ∀ i : Fin N, s.nodeNext i ≤ c → s.nodeHorizon i ≤ c

/-- Inductive ghost-free invariant for the improved failure-sensitive Safra algorithm. -/
private def SafraInv (s : SafraState N) : Prop :=
  (s.initDone = false →
    s.token = none ∧
    s.announced = none ∧
    (∀ i : Fin N, (s.node i).seq = 0) ∧
    (∑ i : Fin N, (s.node i).count) = (s.basicMsgs.card : ℤ) ∧
    (∀ m ∈ s.basicMsgs, m.seq = 0)) ∧
  (s.initDone = true →
    (s.announced = none → ∃ p tok, s.token = some (p, tok)) ∧
    (s.announced.isSome → s.Terminated) ∧
    (∀ p tok, s.token = some (p, tok) →
      p.val = s.stepCount % N ∧
      (∀ i : Fin N, (s.node i).seq = s.stepCount / N + if i < p then 1 else 0) ∧
      N - 1 ≤ s.tokHorizon p tok ∧
      tok.count + (∑ i : Fin N, (s.node i).count) = (s.basicMsgs.card : ℤ) ∧
      (∀ m ∈ s.basicMsgs, m.sendProgress ≤ s.nodeNext m.src) ∧
      (∀ c, SafraCutValid s p tok c → 0 ≤ s.cutExcess tok c) ∧
      (∀ c, SafraCutValid s p tok c →
        ((∃ i : Fin N, c < s.nodeNext i ∧ (s.node i).active = true) ∨
          (∃ m ∈ s.basicMsgs, c < m.sendProgress)) →
        1 ≤ s.cutExcess tok c)))

end InvariantDefs

section ArithmeticHelpers

variable {N : ℕ}

private theorem nodeNext_eq_stepCount_add_ringDist [NeZero N] {s : SafraState N} {p : Fin N}
    (hp : p.val = s.stepCount % N)
    (hseq : ∀ i : Fin N, (s.node i).seq = s.stepCount / N + if i < p then 1 else 0)
    (i : Fin N) :
    s.nodeNext i = s.stepCount + ringDist p i := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hdiv : s.stepCount / N * N + s.stepCount % N = s.stepCount := Nat.div_add_mod' s.stepCount N
  unfold SafraState.nodeNext
  rw [hseq i]
  by_cases hpi : p.val ≤ i.val
  · have hnotlt : ¬ i < p := by rw [Fin.lt_def]; omega
    rw [ringDist_of_le hpi]
    simp only [hnotlt, ↓reduceIte, add_zero]
    omega
  · have hlt : i < p := by rw [Fin.lt_def]; omega
    rw [ringDist_of_gt (Nat.lt_of_not_le hpi)]
    simp only [hlt, ↓reduceIte, Nat.add_mul, Nat.one_mul]
    omega

private theorem nodeNext_self_eq_stepCount [NeZero N] {s : SafraState N} {p : Fin N}
    (hp : p.val = s.stepCount % N)
    (hseq : ∀ i : Fin N, (s.node i).seq = s.stepCount / N + if i < p then 1 else 0) :
    s.nodeNext p = s.stepCount := by
  rw [nodeNext_eq_stepCount_add_ringDist hp hseq p, ringDist_self, add_zero]

private theorem nodeNext_ge_stepCount [NeZero N] {s : SafraState N} {p : Fin N}
    (hp : p.val = s.stepCount % N)
    (hseq : ∀ i : Fin N, (s.node i).seq = s.stepCount / N + if i < p then 1 else 0)
    (i : Fin N) :
    s.stepCount ≤ s.nodeNext i ∧ s.nodeNext i < s.stepCount + N := by
  rw [nodeNext_eq_stepCount_add_ringDist hp hseq i]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (ringDist_lt p i) _⟩

private theorem offending_of_nodeNext_lt_sendProgress [NeZero N] {s : SafraState N} {p : Fin N}
    (hp : p.val = s.stepCount % N)
    (hseq : ∀ i : Fin N, (s.node i).seq = s.stepCount / N + if i < p then 1 else 0)
    {m : BasicMsg N} (hm : m.sendProgress ≤ s.nodeNext m.src)
    (hlt : s.nodeNext m.dst < m.sendProgress) :
    SafraState.isOffending m.dst m.src (s.node m.dst).seq m.seq = true ∧
      s.nodeNext m.dst + ringDist m.dst m.src = m.sendProgress := by
  have hdst_ge := (nodeNext_ge_stepCount hp hseq m.dst).1
  have hsrc_lt := (nodeNext_ge_stepCount hp hseq m.src).2
  have hbound : m.sendProgress < s.nodeNext m.dst + N := by omega
  unfold SafraState.nodeNext BasicMsg.sendProgress at hlt hbound ⊢
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hsrc_ltN := m.src.isLt
  have hdst_ltN := m.dst.isLt
  by_cases hgt : m.dst.val < m.src.val
  · have hmseq : m.seq = (s.node m.dst).seq := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h1 | h2
      · have : m.seq + 1 ≤ (s.node m.dst).seq := h1
        have : (m.seq + 1) * N ≤ (s.node m.dst).seq * N := Nat.mul_le_mul_right N this
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      · have : (s.node m.dst).seq + 1 ≤ m.seq := h2
        have : ((s.node m.dst).seq + 1) * N ≤ m.seq * N := Nat.mul_le_mul_right N this
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
    refine ⟨?_, ?_⟩
    · rw [SafraState.isOffending_eq_true_iff]
      exact Or.inr ⟨hgt, hmseq⟩
    · rw [ringDist_of_le (Nat.le_of_lt hgt), hmseq]
      omega
  · have hmseq : m.seq = (s.node m.dst).seq + 1 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h1 | h2
      · have : m.seq ≤ (s.node m.dst).seq := Nat.le_of_lt_succ h1
        have : m.seq * N ≤ (s.node m.dst).seq * N := Nat.mul_le_mul_right N this
        omega
      · have : (s.node m.dst).seq + 2 ≤ m.seq := h2
        have : ((s.node m.dst).seq + 2) * N ≤ m.seq * N := Nat.mul_le_mul_right N this
        rw [Nat.add_mul] at this
        omega
    have hlt_src : m.src.val < m.dst.val := by
      rw [hmseq, Nat.add_mul, Nat.one_mul] at hbound
      omega
    refine ⟨?_, ?_⟩
    · rw [SafraState.isOffending_eq_true_iff]
      exact Or.inl hmseq
    · rw [ringDist_of_gt hlt_src, hmseq, Nat.add_mul, Nat.one_mul]
      omega

private theorem sum_update_int {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℤ)
    (a : α) (v : ℤ) :
    ∑ i ∈ S, Function.update f a v i =
      (∑ i ∈ S, f i) + if a ∈ S then v - f a else 0 := by
  by_cases ha : a ∈ S
  · simp only [ha, ↓reduceIte]
    rw [← Finset.add_sum_erase S (Function.update f a v) ha,
      ← Finset.add_sum_erase S f ha, Function.update_self]
    have hrest : ∑ i ∈ S.erase a, Function.update f a v i = ∑ i ∈ S.erase a, f i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) v f
    rw [hrest]
    omega
  · simp only [ha, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun i hi =>
      Function.update_of_ne (fun h => by subst h; exact ha hi) v f

private theorem sum_update_nat {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (a : α) (v : ℕ) (ha : a ∈ S) :
    ∑ i ∈ S, Function.update f a v i + f a = (∑ i ∈ S, f i) + v := by
  rw [← Finset.add_sum_erase S (Function.update f a v) ha,
    ← Finset.add_sum_erase S f ha, Function.update_self]
  have hrest : ∑ i ∈ S.erase a, Function.update f a v i = ∑ i ∈ S.erase a, f i :=
    Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) v f
  rw [hrest]
  omega

private theorem filter_card_cons {α : Type*} (p : α → Prop) [DecidablePred p]
    (a : α) (s : Multiset α) :
    ((a ::ₘ s).filter p).card = (s.filter p).card + if p a then 1 else 0 := by
  rw [Multiset.filter_cons]
  split_ifs <;> simp

private theorem filter_card_erase {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    {a : α} {s : Multiset α} (hmem : a ∈ s) :
    (s.filter p).card = ((s.erase a).filter p).card + if p a then 1 else 0 := by
  conv_lhs => rw [← Multiset.cons_erase hmem, filter_card_cons]

end ArithmeticHelpers

section SafetyProof

variable {N : ℕ}

private theorem safraInv_init (initActive : Fin N → Bool) :
    SafraInv (safraInitState initActive) := by
  refine ⟨fun _ => ⟨rfl, rfl, fun _ => rfl, by simp, fun _ hm => by simp at hm⟩,
    fun h => by simp at h⟩

private theorem safraInv_trInv [NeZero N] : (safraLTS N).TrInv (SafraInv (N := N)) := by
  intro s a s' htr hinv
  rcases hinv with ⟨hpre, hpost⟩
  cases a with
  | internal i =>
    obtain ⟨_, rfl⟩ := safraTr_internal_iff.mp htr
    exact ⟨hpre, hpost⟩
  | becomePassive i =>
    obtain ⟨_, rfl⟩ := safraTr_becomePassive_iff.mp htr
    have hnd_seq : ∀ j, ((s.becomePassiveState i).node j).seq = (s.node j).seq := fun j => by
      by_cases hj : j = i <;> simp [hj]
    have hnd_cnt : ∀ j, ((s.becomePassiveState i).node j).count = (s.node j).count := fun j => by
      by_cases hj : j = i <;> simp [hj]
    have hnd_blk : ∀ j, ((s.becomePassiveState i).node j).black = (s.node j).black := fun j => by
      by_cases hj : j = i <;> simp [hj]
    have hstep_eq : (s.becomePassiveState i).stepCount = s.stepCount := by
      unfold SafraState.stepCount
      exact Finset.sum_congr rfl fun j _ => hnd_seq j
    have hsum_all : ∑ j : Fin N, ((s.becomePassiveState i).node j).count =
        ∑ j : Fin N, (s.node j).count :=
      Finset.sum_congr rfl fun j _ => hnd_cnt j
    have hnext_eq : ∀ j, (s.becomePassiveState i).nodeNext j = s.nodeNext j := fun j => by
      unfold SafraState.nodeNext; rw [hnd_seq j]
    have hhor_eq : ∀ j, (s.becomePassiveState i).nodeHorizon j = s.nodeHorizon j := fun j => by
      unfold SafraState.nodeHorizon; rw [hnext_eq j, hnd_blk j]
    have hcut_eq : ∀ tok c, (s.becomePassiveState i).cutExcess tok c = s.cutExcess tok c :=
      fun tok c => by
        unfold SafraState.cutExcess SafraState.cutSum
        have hfilt : (Finset.univ.filter fun j => (s.becomePassiveState i).nodeNext j ≤ c) =
            Finset.univ.filter fun j => s.nodeNext j ≤ c := by
          ext j; simp [hnext_eq]
        rw [hfilt, Finset.sum_congr rfl fun j _ => hnd_cnt j]
        rfl
    refine ⟨fun hf => ?_, fun ht => ?_⟩
    · obtain ⟨htok, hann, hseq0, hsum, hm0⟩ := hpre hf
      refine ⟨htok, hann, fun j => (hnd_seq j).trans (hseq0 j), ?_, hm0⟩
      rw [hsum_all]
      exact hsum
    · obtain ⟨hdom, hannT, htokAll⟩ := hpost ht
      refine ⟨hdom, fun hann => (hannT hann).step htr |>.2, fun p tok htok => ?_⟩
      obtain ⟨hp, hseq, hN1, hcons, hmsg, hphi, hpsi⟩ := htokAll p tok htok
      have hcutV : ∀ c, SafraCutValid (s.becomePassiveState i) p tok c ↔ SafraCutValid s p tok c :=
        fun c => by
          simp only [SafraCutValid, SafraState.tokHorizon, hstep_eq, hnext_eq, hhor_eq]
      refine ⟨hstep_eq ▸ hp, fun j => by rw [hnd_seq, hstep_eq]; exact hseq j,
        by simpa [SafraState.tokHorizon, hstep_eq] using hN1,
        by rw [hsum_all]; exact hcons,
        fun m hm => by simpa [hnext_eq] using hmsg m hm,
        fun c hc => by rw [hcut_eq]; exact hphi c ((hcutV c).mp hc),
        fun c hc hant => ?_⟩
      rw [hcut_eq]
      refine hpsi c ((hcutV c).mp hc) ?_
      rcases hant with ⟨j, hjc, hjact⟩ | ⟨m, hm, hmc⟩
      · refine Or.inl ⟨j, by simpa [hnext_eq] using hjc, ?_⟩
        by_cases hji : j = i
        · subst hji; simp at hjact
        · simpa [hji] using hjact
      · exact Or.inr ⟨m, hm, hmc⟩
  | initSend =>
    obtain ⟨⟨hf, hact0, hann0⟩, rfl⟩ := safraTr_initSend_iff.mp htr
    obtain ⟨_, _, hseq0, hsum0, hm0⟩ := hpre hf
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    have hstep1 : s.initSendState.stepCount = 1 := by
      have hupd : (fun j : Fin N => (s.initSendState.node j).seq) =
          Function.update (fun _ : Fin N => 0) 0 1 := by
        funext j
        by_cases hj : j = 0 <;> simp [hj, hseq0]
      unfold SafraState.stepCount
      rw [hupd]
      have h1 := sum_update_nat (Finset.univ : Finset (Fin N)) (fun _ => 0) 0 1 (Finset.mem_univ 0)
      simpa using h1
    have hseq1 : ∀ i : Fin N,
        (s.initSendState.node i).seq =
          s.initSendState.stepCount / N + if i < ringNext (0 : Fin N) then 1 else 0 := by
      intro i
      rw [hstep1]
      rcases eq_or_ne N 1 with hN1 | hNne1
      · have hi0 : i = 0 := Fin.ext (by omega)
        subst hi0
        have hnotlt : ¬ (0 : Fin N) < ringNext (0 : Fin N) := by
          rw [Fin.lt_def]; simp [hN1]
        have hdiv1 : 1 / N = 1 := by rw [hN1]
        simp only [SafraState.initSendState_node, Function.update_self, hdiv1, hnotlt, ↓reduceIte,
          add_zero]
      · have hN2 : 2 ≤ N := by have := Nat.pos_of_ne_zero (NeZero.ne N); omega
        have hdiv0 : 1 / N = 0 := Nat.div_eq_of_lt (by omega)
        have hr1 : (ringNext (0 : Fin N)).val = 1 := by
          simp [Nat.mod_eq_of_lt (by omega : 1 < N)]
        rw [hdiv0, zero_add]
        by_cases hi0 : i = 0
        · subst hi0
          have hlt : (0 : Fin N) < ringNext (0 : Fin N) := by
            rw [Fin.lt_def, hr1]; simp
          simp only [SafraState.initSendState_node, Function.update_self, hlt, ↓reduceIte]
        · have hnotlt : ¬ i < ringNext (0 : Fin N) := by
            rw [Fin.lt_def, hr1]
            have hne : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            omega
          simp only [SafraState.initSendState_node, Function.update_of_ne hi0, hnotlt, ↓reduceIte,
            hseq0 i]
    have hp1 : (ringNext (0 : Fin N)).val = s.initSendState.stepCount % N := by
      rw [hstep1]; simp
    have hhor1 : s.initSendState.tokHorizon (ringNext (0 : Fin N))
        ⟨(s.node 0).count, lastNode⟩ = if N = 1 then 1 else N - 1 := by
      unfold SafraState.tokHorizon
      rw [hstep1]
      rcases eq_or_ne N 1 with hN1 | hNne1
      · simp only [hN1, ↓reduceIte]
        have heq : ringNext (0 : Fin N) = lastNode := Fin.ext (by simp [hN1])
        rw [heq, ringDist_self]
      · have hN2 : 2 ≤ N := by have := Nat.pos_of_ne_zero (NeZero.ne N); omega
        simp only [hNne1, ↓reduceIte]
        have hr1 : (ringNext (0 : Fin N)).val = 1 := by
          simp [Nat.mod_eq_of_lt (by omega : 1 < N)]
        rw [ringDist_of_le (by rw [hr1, lastNode_val]; omega), hr1, lastNode_val]
        omega
    have hcons1 : (s.node 0).count + ∑ i : Fin N, (s.initSendState.node i).count =
        (s.basicMsgs.card : ℤ) := by
      have hupd : (fun i : Fin N => (s.initSendState.node i).count) =
          Function.update (fun i => (s.node i).count) 0 0 := by
        funext i
        by_cases hi : i = 0 <;> simp [hi]
      rw [hupd, sum_update_int]
      simp only [Finset.mem_univ, ↓reduceIte]
      omega
    refine ⟨fun _ => ⟨ringNext 0, ⟨(s.node 0).count, lastNode⟩, rfl⟩,
      fun h => by simp [hann0] at h, fun p tok htok => ?_⟩
    simp only [SafraState.initSendState_token, Option.some.injEq, Prod.mk.injEq] at htok
    rcases htok with ⟨rfl, rfl⟩
    have hN1_le : N - 1 ≤ s.initSendState.tokHorizon (ringNext 0) ⟨(s.node 0).count, lastNode⟩ := by
      rw [hhor1]; split_ifs <;> omega
    have hnodeNext1 : ∀ i : Fin N, s.initSendState.nodeNext i = if i = 0 then N else i.val := by
      intro i
      unfold SafraState.nodeNext
      by_cases hi0 : i = 0
      · subst hi0; simp
      · simp [hi0, hseq0 i]
    have hcut_eq0 : ∀ c, N - 1 ≤ c →
        s.initSendState.cutExcess ⟨(s.node 0).count, lastNode⟩ c = 0 := by
      intro c hc
      have hfilt_m : s.basicMsgs.filter (fun m => m.sendProgress ≤ c) = s.basicMsgs := by
        refine Multiset.filter_eq_self.mpr fun m hm => ?_
        unfold BasicMsg.sendProgress
        rw [hm0 m hm, Nat.zero_mul, Nat.zero_add]
        have := m.src.isLt; omega
      have hsum_eq : (s.node 0).count +
          ∑ i ∈ Finset.univ.filter (fun i => s.initSendState.nodeNext i ≤ c),
            (s.initSendState.node i).count =
          (s.node 0).count + ∑ i : Fin N, (s.initSendState.node i).count := by
        congr 1
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hni => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnodeNext1 i] at hni
        by_cases hi0 : i = 0
        · subst hi0; simp
        · exfalso; simp only [hi0, ↓reduceIte] at hni; have := i.isLt; omega
      unfold SafraState.cutExcess SafraState.cutSum
      simp only [SafraState.initSendState_basicMsgs]
      rw [hfilt_m]
      change ((s.node 0).count +
          ∑ i ∈ Finset.univ.filter (fun i => s.initSendState.nodeNext i ≤ c),
            (s.initSendState.node i).count) - (s.basicMsgs.card : ℤ) = 0
      rw [hsum_eq, hcons1, sub_self]
    refine ⟨hp1, hseq1, hN1_le, hcons1, ?_, ?_, ?_⟩
    · intro m hm
      unfold BasicMsg.sendProgress
      rw [hm0 m hm, Nat.zero_mul, Nat.zero_add, hnodeNext1 m.src]
      split_ifs <;> omega
    · intro c hc
      rw [hcut_eq0 c (le_trans hN1_le hc.1)]
    · intro c hc hant
      have hN1c : N - 1 ≤ c := le_trans hN1_le hc.1
      exfalso
      rcases hant with ⟨i, hic, hiact⟩ | ⟨m, hm, hmc⟩
      · rw [hnodeNext1 i] at hic
        by_cases hi0 : i = 0
        · subst hi0; simp [hact0] at hiact
        · simp only [hi0, ↓reduceIte] at hic; have := i.isLt; omega
      · unfold BasicMsg.sendProgress at hmc
        rw [hm0 m hm, Nat.zero_mul, Nat.zero_add] at hmc
        have := m.src.isLt; omega
  | sendBasic src dst =>
    obtain ⟨⟨hact, _⟩, rfl⟩ := safraTr_sendBasic_iff.mp htr
    have hnd_seq : ∀ j, ((s.sendBasicState src dst).node j).seq = (s.node j).seq := fun j => by
      by_cases hj : j = src <;> simp [hj]
    have hnd_blk : ∀ j, ((s.sendBasicState src dst).node j).black = (s.node j).black :=
      fun j => by by_cases hj : j = src <;> simp [hj]
    have hnd_act : ∀ j, ((s.sendBasicState src dst).node j).active = (s.node j).active :=
      fun j => by by_cases hj : j = src <;> simp [hj]
    have hstep_eq : (s.sendBasicState src dst).stepCount = s.stepCount := by
      unfold SafraState.stepCount
      exact Finset.sum_congr rfl fun j _ => hnd_seq j
    have hnext_eq : ∀ j, (s.sendBasicState src dst).nodeNext j = s.nodeNext j := fun j => by
      unfold SafraState.nodeNext; rw [hnd_seq j]
    have hhor_eq : ∀ j, (s.sendBasicState src dst).nodeHorizon j = s.nodeHorizon j := fun j => by
      unfold SafraState.nodeHorizon; rw [hnext_eq j, hnd_blk j]
    have hsum_cnt : ∀ S : Finset (Fin N),
        ∑ i ∈ S, ((s.sendBasicState src dst).node i).count =
          (∑ i ∈ S, (s.node i).count) + if src ∈ S then 1 else 0 := fun S => by
      have hupd : (fun i : Fin N => ((s.sendBasicState src dst).node i).count) =
          Function.update (fun i => (s.node i).count) src ((s.node src).count + 1) := by
        funext i; by_cases hi : i = src <;> simp [hi]
      rw [hupd, sum_update_int]
      split_ifs <;> omega
    refine ⟨fun hf => ?_, fun ht => ?_⟩
    · obtain ⟨htok, hann, hseq0, hsum, hm0⟩ := hpre hf
      refine ⟨htok, hann, fun j => (hnd_seq j).trans (hseq0 j), ?_, ?_⟩
      · rw [hsum_cnt Finset.univ]
        simp only [Finset.mem_univ, ↓reduceIte, SafraState.sendBasicState_basicMsgs,
          Multiset.card_cons]
        omega
      · intro m hm
        simp only [SafraState.sendBasicState_basicMsgs, Multiset.mem_cons] at hm
        rcases hm with rfl | hm'
        · exact hseq0 src
        · exact hm0 m hm'
    · obtain ⟨hdom, hannT, htokAll⟩ := hpost ht
      refine ⟨hdom, fun hann => by have := (hannT hann).1 src; simp [hact] at this,
        fun p tok htok => ?_⟩
      obtain ⟨hp, hseq, hN1, hcons, hmsg, hphi, hpsi⟩ := htokAll p tok htok
      have hcutV : ∀ c,
          SafraCutValid (s.sendBasicState src dst) p tok c ↔ SafraCutValid s p tok c := fun c => by
        simp only [SafraCutValid, SafraState.tokHorizon, hstep_eq, hnext_eq, hhor_eq]
      have hcut_eq : ∀ c, (s.sendBasicState src dst).cutExcess tok c = s.cutExcess tok c := by
        intro c
        unfold SafraState.cutExcess SafraState.cutSum
        have hfilt : (Finset.univ.filter fun i => (s.sendBasicState src dst).nodeNext i ≤ c) =
            Finset.univ.filter fun i => s.nodeNext i ≤ c := by
          ext i; simp [hnext_eq]
        rw [hfilt, hsum_cnt]
        have hfc := filter_card_cons (fun m : BasicMsg N => m.sendProgress ≤ c)
          ⟨src, dst, (s.node src).seq⟩ s.basicMsgs
        change (tok.count + ((∑ i ∈ Finset.univ.filter fun i => s.nodeNext i ≤ c,
            (s.node i).count) +
            if src ∈ Finset.univ.filter fun i => s.nodeNext i ≤ c then 1 else 0)) -
            (((⟨src, dst, (s.node src).seq⟩ ::ₘ s.basicMsgs).filter
              fun m => m.sendProgress ≤ c).card : ℤ) =
          (tok.count + ∑ i ∈ Finset.univ.filter fun i => s.nodeNext i ≤ c, (s.node i).count) -
            ((s.basicMsgs.filter fun m => m.sendProgress ≤ c).card : ℤ)
        rw [hfc]
        have hmem_iff : (src ∈ Finset.univ.filter fun i => s.nodeNext i ≤ c) ↔
            (⟨src, dst, (s.node src).seq⟩ : BasicMsg N).sendProgress ≤ c := by
          rw [Finset.mem_filter]
          simp [BasicMsg.sendProgress, SafraState.nodeNext]
        by_cases hle : (⟨src, dst, (s.node src).seq⟩ : BasicMsg N).sendProgress ≤ c
        · have hmem : src ∈ Finset.univ.filter fun i => s.nodeNext i ≤ c := hmem_iff.mpr hle
          simp only [hmem, hle, ↓reduceIte]
          omega
        · have hmem : src ∉ Finset.univ.filter fun i => s.nodeNext i ≤ c := mt hmem_iff.mp hle
          simp only [hmem, hle, ↓reduceIte]
          omega
      refine ⟨hstep_eq ▸ hp, fun j => by rw [hnd_seq, hstep_eq]; exact hseq j,
        by simpa [SafraState.tokHorizon, hstep_eq] using hN1, ?_, ?_, ?_, ?_⟩
      · rw [hsum_cnt Finset.univ]
        simp only [Finset.mem_univ, ↓reduceIte, SafraState.sendBasicState_basicMsgs,
          Multiset.card_cons]
        omega
      · intro m hm
        simp only [SafraState.sendBasicState_basicMsgs, Multiset.mem_cons] at hm
        rw [hnext_eq]
        rcases hm with rfl | hm'
        · exact le_rfl
        · exact hmsg m hm'
      · intro c hc
        rw [hcut_eq]; exact hphi c ((hcutV c).mp hc)
      · intro c hc hant
        rw [hcut_eq]
        refine hpsi c ((hcutV c).mp hc) ?_
        rcases hant with ⟨i, hic, hiact⟩ | ⟨m, hm, hmc⟩
        · exact Or.inl ⟨i, by simpa [hnext_eq] using hic, (hnd_act i).symm.trans hiact⟩
        · simp only [SafraState.sendBasicState_basicMsgs, Multiset.mem_cons] at hm
          rcases hm with rfl | hm'
          · exact Or.inl ⟨src, hmc, hact⟩
          · exact Or.inr ⟨m, hm', hmc⟩
  | recvBasic src dst mSeq =>
    obtain ⟨hmem, rfl⟩ := safraTr_recvBasic_iff.mp htr
    have hnd_seq : ∀ j, ((s.recvBasicState src dst mSeq).node j).seq = (s.node j).seq :=
      fun j => by by_cases hj : j = dst <;> simp [hj]
    have hstep_eq : (s.recvBasicState src dst mSeq).stepCount = s.stepCount := by
      unfold SafraState.stepCount
      exact Finset.sum_congr rfl fun j _ => hnd_seq j
    have hnext_eq : ∀ j, (s.recvBasicState src dst mSeq).nodeNext j = s.nodeNext j :=
      fun j => by unfold SafraState.nodeNext; rw [hnd_seq j]
    have hhor_ge : ∀ j, s.nodeHorizon j ≤ (s.recvBasicState src dst mSeq).nodeHorizon j := by
      intro j
      unfold SafraState.nodeHorizon
      rw [hnext_eq j]
      by_cases hj : j = dst
      · subst hj
        simp only [SafraState.recvBasicState_node, Function.update_self]
        split_ifs
        · rw [ringDist_furthest]; exact Nat.add_le_add_left (le_max_left _ _) _
        · exact le_rfl
      · simp [hj]
    have hsum_cnt : ∀ S : Finset (Fin N),
        ∑ i ∈ S, ((s.recvBasicState src dst mSeq).node i).count =
          (∑ i ∈ S, (s.node i).count) - if dst ∈ S then 1 else 0 := fun S => by
      have hupd : (fun i : Fin N => ((s.recvBasicState src dst mSeq).node i).count) =
          Function.update (fun i => (s.node i).count) dst ((s.node dst).count - 1) := by
        funext i; by_cases hi : i = dst <;> simp [hi]
      rw [hupd, sum_update_int]
      split_ifs <;> omega
    have hcard_erase : (s.basicMsgs.card : ℤ) =
        ((s.basicMsgs.erase ⟨src, dst, mSeq⟩).card : ℤ) + 1 := by
      conv_lhs => rw [← Multiset.cons_erase hmem, Multiset.card_cons]
      push_cast; omega
    refine ⟨fun hf => ?_, fun ht => ?_⟩
    · obtain ⟨htok, hann, hseq0, hsum, hm0⟩ := hpre hf
      refine ⟨htok, hann, fun j => (hnd_seq j).trans (hseq0 j), ?_,
        fun m hm => hm0 m (Multiset.mem_of_mem_erase hm)⟩
      rw [hsum_cnt Finset.univ]
      simp only [Finset.mem_univ, ↓reduceIte, SafraState.recvBasicState_basicMsgs]
      omega
    · obtain ⟨hdom, hannT, htokAll⟩ := hpost ht
      refine ⟨hdom, fun hann => absurd hmem (by simp [(hannT hann).2]), fun p tok htok => ?_⟩
      obtain ⟨hp, hseq, hN1, hcons, hmsg, hphi, hpsi⟩ := htokAll p tok htok
      have hcut_imp : ∀ c,
          SafraCutValid (s.recvBasicState src dst mSeq) p tok c → SafraCutValid s p tok c :=
        fun c hc => ⟨by simpa [SafraState.tokHorizon, hstep_eq] using hc.1,
          fun i hi => le_trans (hhor_ge i) (hc.2 i (by simpa [hnext_eq] using hi))⟩
      have hcut_rel : ∀ c,
          (s.recvBasicState src dst mSeq).cutExcess tok c =
            s.cutExcess tok c - (if s.nodeNext dst ≤ c then 1 else 0) +
              (if (⟨src, dst, mSeq⟩ : BasicMsg N).sendProgress ≤ c then 1 else 0) := by
        intro c
        unfold SafraState.cutExcess SafraState.cutSum
        have hfilt : (Finset.univ.filter fun i =>
            (s.recvBasicState src dst mSeq).nodeNext i ≤ c) =
            Finset.univ.filter fun i => s.nodeNext i ≤ c := by
          ext i; simp [hnext_eq]
        rw [hfilt, hsum_cnt]
        have hfe := filter_card_erase (fun m : BasicMsg N => m.sendProgress ≤ c) hmem
        simp only [SafraState.recvBasicState_basicMsgs, Finset.mem_filter, Finset.mem_univ,
          true_and]
        split_ifs at hfe ⊢ <;> omega
      have hdst_le_imp : ∀ c,
          SafraCutValid (s.recvBasicState src dst mSeq) p tok c →
          s.nodeNext dst ≤ c → (⟨src, dst, mSeq⟩ : BasicMsg N).sendProgress ≤ c := by
        intro c hc hdst_le
        by_contra hgt
        have hlt : s.nodeNext dst < (⟨src, dst, mSeq⟩ : BasicMsg N).sendProgress := by omega
        obtain ⟨hoff, hadd⟩ := offending_of_nodeNext_lt_sendProgress hp hseq (hmsg _ hmem) hlt
        dsimp only at hoff hadd
        have hhor_dst := hc.2 dst (by simpa [hnext_eq] using hdst_le)
        unfold SafraState.nodeHorizon at hhor_dst
        rw [hnext_eq dst] at hhor_dst
        simp only [SafraState.recvBasicState_node, Function.update_self, hoff, ↓reduceIte,
          ringDist_furthest] at hhor_dst
        have hge : s.nodeNext dst + ringDist dst src ≤
            s.nodeNext dst + max (ringDist dst (s.node dst).black) (ringDist dst src) :=
          Nat.add_le_add_left (le_max_right _ _) _
        omega
      refine ⟨hstep_eq ▸ hp, fun j => by rw [hnd_seq, hstep_eq]; exact hseq j,
        by simpa [SafraState.tokHorizon, hstep_eq] using hN1, ?_, ?_, ?_, ?_⟩
      · rw [hsum_cnt Finset.univ]
        simp only [Finset.mem_univ, ↓reduceIte, SafraState.recvBasicState_basicMsgs]
        omega
      · intro m hm
        rw [hnext_eq]
        exact hmsg m (Multiset.mem_of_mem_erase hm)
      · intro c hc
        have h0 := hphi c (hcut_imp c hc)
        rw [hcut_rel c]
        by_cases hdst_le : s.nodeNext dst ≤ c
        · have hm_le := hdst_le_imp c hc hdst_le
          simp only [hdst_le, hm_le, ↓reduceIte]
          omega
        · simp only [hdst_le, ↓reduceIte]
          split_ifs <;> omega
      · intro c hc hant
        have h0 := hphi c (hcut_imp c hc)
        rw [hcut_rel c]
        by_cases hdst_le : s.nodeNext dst ≤ c
        · have hm_le := hdst_le_imp c hc hdst_le
          simp only [hdst_le, hm_le, ↓reduceIte]
          have h1 : 1 ≤ s.cutExcess tok c := by
            refine hpsi c (hcut_imp c hc) ?_
            rcases hant with ⟨i, hic, hiact⟩ | ⟨m, hm, hmc⟩
            · have hidst : i ≠ dst := fun h => by rw [h, hnext_eq] at hic; omega
              exact Or.inl ⟨i, by simpa [hnext_eq] using hic,
                by simpa [hidst] using hiact⟩
            · exact Or.inr ⟨m, Multiset.mem_of_mem_erase hm, hmc⟩
          omega
        · simp only [hdst_le, ↓reduceIte]
          by_cases hm_le : (⟨src, dst, mSeq⟩ : BasicMsg N).sendProgress ≤ c
          · simp only [hm_le, ↓reduceIte]; omega
          · simp only [hm_le, ↓reduceIte]
            have h1 := hpsi c (hcut_imp c hc) (Or.inr ⟨⟨src, dst, mSeq⟩, hmem, by omega⟩)
            omega
  | recvToken i =>
    obtain ⟨tok, htok, hact_i, hann_i, rfl⟩ := safraTr_recvToken_iff.mp htr
    have ht : s.initDone = true := by
      cases hinit : s.initDone
      · exfalso; rw [(hpre hinit).1] at htok; cases htok
      · rfl
    obtain ⟨hdom, hannT, htokAll⟩ := hpost ht
    obtain ⟨hp, hseq, hN1, hcons, hmsg, hphi, hpsi⟩ := htokAll i tok htok
    by_cases hcond : tok.count + (s.node i).count = 0 ∧ furthest i (s.node i).black tok.black = i
    · rw [SafraState.recvTokenState_of_announce s i tok hcond]
      rcases hcond with ⟨hsum0, hblk0⟩
      obtain ⟨hblk_i, hblk_t⟩ := (furthest_eq_self_iff i (s.node i).black tok.black).mp hblk0
      have hcut_k : SafraCutValid s i tok s.stepCount := by
        refine ⟨by simp [SafraState.tokHorizon, hblk_t], fun j hj => ?_⟩
        have hge := (nodeNext_ge_stepCount hp hseq j).1
        have hji : j = i := by
          have heq : s.nodeNext j = s.stepCount := Nat.le_antisymm hj hge
          rw [nodeNext_eq_stepCount_add_ringDist hp hseq j] at heq
          exact (ringDist_eq_zero_iff i j).mp (by omega)
        subst hji
        simp [SafraState.nodeHorizon, nodeNext_self_eq_stepCount hp hseq, hblk_i]
      have hfilt_i : Finset.univ.filter (fun j => s.nodeNext j ≤ s.stepCount) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hj
          have hge := (nodeNext_ge_stepCount hp hseq j).1
          have heq : s.nodeNext j = s.stepCount := Nat.le_antisymm hj hge
          rw [nodeNext_eq_stepCount_add_ringDist hp hseq j] at heq
          exact (ringDist_eq_zero_iff i j).mp (by omega)
        · rintro rfl
          exact le_of_eq (nodeNext_self_eq_stepCount hp hseq)
      have hcs : s.cutSum tok s.stepCount = 0 := by
        unfold SafraState.cutSum
        rw [hfilt_i, Finset.sum_singleton]
        exact hsum0
      have hphi_k := hphi s.stepCount hcut_k
      unfold SafraState.cutExcess at hphi_k
      rw [hcs] at hphi_k
      have hm_le0 : (s.basicMsgs.filter (fun m => m.sendProgress ≤ s.stepCount)).card = 0 := by
        omega
      have hex_k0 : s.cutExcess tok s.stepCount = 0 := by
        unfold SafraState.cutExcess
        rw [hcs, hm_le0]
        simp
      have hterm_s : s.Terminated := by
        refine ⟨fun j => ?_, ?_⟩
        · by_cases hji : j = i
          · exact hji ▸ hact_i
          · by_contra hact_j
            have hjtrue : (s.node j).active = true := Bool.eq_true_of_not_eq_false hact_j
            have hjgt : s.stepCount < s.nodeNext j := by
              rw [nodeNext_eq_stepCount_add_ringDist hp hseq j]
              have hpos := (ringDist_pos_iff i j).mpr hji
              omega
            have h1 := hpsi s.stepCount hcut_k (Or.inl ⟨j, hjgt, hjtrue⟩)
            omega
        · refine Multiset.eq_zero_of_forall_notMem fun m hm => ?_
          by_cases hle : m.sendProgress ≤ s.stepCount
          · have hpos : 0 < (s.basicMsgs.filter (fun m => m.sendProgress ≤ s.stepCount)).card :=
              Multiset.card_pos_iff_exists_mem.mpr ⟨m, Multiset.mem_filter.mpr ⟨hm, hle⟩⟩
            omega
          · have h1 := hpsi s.stepCount hcut_k (Or.inr ⟨m, hm, by omega⟩)
            omega
      refine ⟨fun hf => by simp [ht] at hf, fun _ => ?_⟩
      refine ⟨fun h => by simp at h, fun _ => ?_, fun _ _ h => by simp at h⟩
      refine ⟨fun j => ?_, hterm_s.2⟩
      by_cases hj : j = i <;> simp [hj, hterm_s.1]
    · rw [SafraState.recvTokenState_of_forward s i tok hcond]
      let b' := furthest i (s.node i).black tok.black
      let tok' : SafraToken N :=
        { count := tok.count + (s.node i).count, black := furthest i b' (ringNext i) }
      let s' : SafraState N :=
        { node := Function.update s.node i
            { s.node i with count := 0, black := i, seq := (s.node i).seq + 1 }
          basicMsgs := s.basicMsgs
          token := some (ringNext i, tok')
          initDone := s.initDone
          announced := s.announced }
      change SafraInv s'
      have hstep' : s'.stepCount = s.stepCount + 1 := by
        have hupd : (fun j : Fin N => (s'.node j).seq) =
            Function.update (fun j => (s.node j).seq) i ((s.node i).seq + 1) := by
          funext j; by_cases hj : j = i <;> simp [s', hj]
        have hsum := sum_update_nat (Finset.univ : Finset (Fin N))
          (fun j => (s.node j).seq) i ((s.node i).seq + 1) (Finset.mem_univ i)
        have hseq_eq : s'.stepCount =
            ∑ j : Fin N, Function.update (fun j => (s.node j).seq) i ((s.node i).seq + 1) j := by
          unfold SafraState.stepCount
          exact Finset.sum_congr rfl fun j _ => congrFun hupd j
        rw [hseq_eq]
        unfold SafraState.stepCount
        omega
      have hp' : (ringNext i).val = s'.stepCount % N := by
        simp only [ringNext_val, hstep', hp, Nat.mod_add_mod]
      have hseq' : ∀ j : Fin N,
          (s'.node j).seq = s'.stepCount / N + if j < ringNext i then 1 else 0 := by
        intro j
        rw [hstep']
        have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
        by_cases hlast : i.val + 1 = N
        · have hmod0 : (s.stepCount + 1) % N = 0 := by
            rw [← Nat.mod_add_mod, ← hp, hlast, Nat.mod_self]
          have hdiv' : (s.stepCount + 1) / N = s.stepCount / N + 1 := by
            have h1 := Nat.div_add_mod' s.stepCount N
            have h2 := Nat.div_add_mod' (s.stepCount + 1) N
            rw [hmod0, add_zero] at h2
            rw [← hp] at h1
            have : (s.stepCount / N + 1) * N = (s.stepCount + 1) / N * N := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            exact (Nat.mul_right_cancel hNpos this).symm
          have hr0 : (ringNext i).val = 0 := by simp [hlast]
          have hnotlt : ¬ j < ringNext i := by rw [Fin.lt_def, hr0]; omega
          simp only [hdiv', hnotlt, ↓reduceIte, add_zero]
          by_cases hji : j = i
          · subst hji
            simp only [s', Function.update_self]
            have hsi := hseq j
            simp only [lt_irrefl, ↓reduceIte, add_zero] at hsi
            omega
          · have hjlt : j < i := by
              rw [Fin.lt_def]; have := j.isLt; have : j.val ≠ i.val := fun h => hji (Fin.ext h)
              omega
            simp only [s', Function.update_of_ne hji, hseq j, hjlt, ↓reduceIte]
        · have hdiv' : (s.stepCount + 1) / N = s.stepCount / N := by
            have h1 := Nat.div_add_mod' s.stepCount N
            have h2 := Nat.div_add_mod' (s.stepCount + 1) N
            have hmod : (s.stepCount + 1) % N = i.val + 1 := by
              rw [← Nat.mod_add_mod, ← hp, Nat.mod_eq_of_lt (by omega)]
            rw [hmod] at h2
            rw [← hp] at h1
            have : s.stepCount / N * N = (s.stepCount + 1) / N * N := by omega
            exact (Nat.mul_right_cancel hNpos this).symm
          have hrval : (ringNext i).val = i.val + 1 := by
            simp [Nat.mod_eq_of_lt (by omega : i.val + 1 < N)]
          rw [hdiv']
          by_cases hji : j = i
          · subst hji
            have hlt : j < ringNext j := by rw [Fin.lt_def, hrval]; omega
            simp only [s', Function.update_self, hlt, ↓reduceIte]
            have hsi := hseq j
            simp only [lt_irrefl, ↓reduceIte, add_zero] at hsi
            omega
          · have hiff : (j < ringNext i) ↔ (j < i) := by
              simp only [Fin.lt_def, hrval]
              have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
              omega
            simp only [s', Function.update_of_ne hji, hseq j, hiff]
      have hhor' : s'.tokHorizon (ringNext i) tok' =
          max (s.stepCount + 1) (max (s.tokHorizon i tok) (s.nodeHorizon i)) := by
        unfold SafraState.tokHorizon SafraState.nodeHorizon
        rw [hstep', nodeNext_self_eq_stepCount hp hseq]
        by_cases hbi : b' = i
        · have hdb : ringDist i b' = 0 := (ringDist_eq_zero_iff i b').mpr hbi
          have hblk_both := (furthest_eq_self_iff i (s.node i).black tok.black).mp hbi
          have htok'_blk : tok'.black = ringNext i := by simp [tok', hbi]
          rw [htok'_blk, ringDist_self, hblk_both.1, hblk_both.2, ringDist_self, add_zero]
          omega
        · have hN2 : 2 ≤ N := by
            by_contra hlt
            exact hbi (Fin.ext (by have := b'.isLt; have := i.isLt; omega))
          have hpos : 1 ≤ ringDist i b' := (ringDist_pos_iff i b').mpr hbi
          have htok'_blk : tok'.black = b' := by
            apply ringDist_injective i
            simp only [tok', ringDist_furthest, ringDist_ringNext hN2 i]
            exact max_eq_left hpos
          rw [htok'_blk]
          have hstep_d := ringDist_ringNext_left (i := i) hbi
          have hdb' : ringDist i b' = max (ringDist i (s.node i).black) (ringDist i tok.black) :=
            ringDist_furthest i (s.node i).black tok.black
          omega
      have hcons' : tok'.count + ∑ j : Fin N, (s'.node j).count = (s'.basicMsgs.card : ℤ) := by
        have hupd : (fun j : Fin N => (s'.node j).count) =
            Function.update (fun j => (s.node j).count) i 0 := by
          funext j; by_cases hj : j = i <;> simp [s', hj]
        simp only [s', tok']
        rw [hupd, sum_update_int]
        simp only [Finset.mem_univ, ↓reduceIte]
        omega
      have hnext_ne : ∀ j, j ≠ i → s'.nodeNext j = s.nodeNext j := fun j hj => by
        simp [SafraState.nodeNext, s', hj]
      have hnext_i' : s'.nodeNext i = s.stepCount + N := by
        unfold SafraState.nodeNext
        simp only [s', Function.update_self, Nat.add_mul, Nat.one_mul]
        have := nodeNext_self_eq_stepCount hp hseq
        unfold SafraState.nodeNext at this
        omega
      have hcut_imp' : ∀ c, SafraCutValid s' (ringNext i) tok' c → SafraCutValid s i tok c := by
        intro c hc
        have hle_max : max (s.stepCount + 1) (max (s.tokHorizon i tok) (s.nodeHorizon i)) ≤ c :=
          hhor' ▸ hc.1
        refine ⟨le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle_max, fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji
          exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle_max
        · have hj' : s'.nodeNext j ≤ c := by rw [hnext_ne j hji]; exact hj
          have hhor_j := hc.2 j hj'
          simpa [SafraState.nodeHorizon, hnext_ne j hji, s', hji] using hhor_j
      have hcut_eq' : ∀ c, SafraCutValid s' (ringNext i) tok' c →
          s'.cutExcess tok' c = s.cutExcess tok c := by
        intro c hc
        have hk1 : s.stepCount + 1 ≤ c := by
          have := hc.1; rw [hhor'] at this; omega
        have hi_in : i ∈ Finset.univ.filter (fun j => s.nodeNext j ≤ c) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            nodeNext_self_eq_stepCount hp hseq]
          omega
        unfold SafraState.cutExcess SafraState.cutSum
        simp only [s', tok']
        have hsum_s : ∑ j ∈ Finset.univ.filter (fun j => s.nodeNext j ≤ c), (s.node j).count =
            (s.node i).count +
              ∑ j ∈ (Finset.univ.filter (fun j => s.nodeNext j ≤ c)).erase i, (s.node j).count :=
          (Finset.add_sum_erase _ _ hi_in).symm
        have hsum_s' : ∑ j ∈ Finset.univ.filter (fun j => s'.nodeNext j ≤ c), (s'.node j).count =
            ∑ j ∈ (Finset.univ.filter (fun j => s.nodeNext j ≤ c)).erase i, (s.node j).count := by
          by_cases hi_in' : i ∈ Finset.univ.filter (fun j => s'.nodeNext j ≤ c)
          · rw [← Finset.add_sum_erase _ _ hi_in']
            have h0 : (s'.node i).count = 0 := by simp [s']
            rw [h0, zero_add]
            have heq_set : (Finset.univ.filter (fun j => s'.nodeNext j ≤ c)).erase i =
                (Finset.univ.filter (fun j => s.nodeNext j ≤ c)).erase i := by
              ext j
              simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨hne, h⟩ => ⟨hne, hnext_ne j hne ▸ h⟩,
                fun ⟨hne, h⟩ => ⟨hne, (hnext_ne j hne).symm ▸ h⟩⟩
            rw [heq_set]
            refine Finset.sum_congr rfl fun j hj => by
              simp [s', Finset.ne_of_mem_erase hj]
          · have heq_set : Finset.univ.filter (fun j => s'.nodeNext j ≤ c) =
                (Finset.univ.filter (fun j => s.nodeNext j ≤ c)).erase i := by
              ext j
              simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hj
                have hne : j ≠ i := fun h => hi_in' (by simpa [h] using hj)
                exact ⟨hne, hnext_ne j hne ▸ hj⟩
              · rintro ⟨hne, hj⟩
                rw [hnext_ne j hne]; exact hj
            rw [heq_set]
            refine Finset.sum_congr rfl fun j hj => by
              simp [s', Finset.ne_of_mem_erase hj]
        change (tok.count + (s.node i).count +
            ∑ j ∈ Finset.univ.filter (fun j => s'.nodeNext j ≤ c), (s'.node j).count) -
            ((s.basicMsgs.filter (fun m => m.sendProgress ≤ c)).card : ℤ) =
          (tok.count + ∑ j ∈ Finset.univ.filter (fun j => s.nodeNext j ≤ c), (s.node j).count) -
            ((s.basicMsgs.filter (fun m => m.sendProgress ≤ c)).card : ℤ)
        rw [hsum_s, hsum_s']
        omega
      refine ⟨fun hf => by simp [s', ht] at hf, fun _ => ?_⟩
      refine ⟨fun _ => ⟨ringNext i, tok', rfl⟩,
        fun hann => by simp [s', hann_i] at hann, fun p tok'' htok'' => ?_⟩
      simp only [s', Option.some.injEq, Prod.mk.injEq] at htok''
      rcases htok'' with ⟨rfl, rfl⟩
      refine ⟨hp', hseq', ?_, hcons', ?_, ?_, ?_⟩
      · rw [hhor']; exact le_trans hN1 (le_trans (le_max_left _ _) (le_max_right _ _))
      · intro m hm
        by_cases hmi : m.src = i
        · have h1 := hmsg m hm
          rw [hmi, nodeNext_self_eq_stepCount hp hseq] at h1
          rw [hmi, hnext_i']; omega
        · rw [hnext_ne m.src hmi]; exact hmsg m hm
      · intro c hc
        rw [hcut_eq' c hc]; exact hphi c (hcut_imp' c hc)
      · intro c hc hant
        rw [hcut_eq' c hc]
        refine hpsi c (hcut_imp' c hc) ?_
        rcases hant with ⟨j, hjc, hjact⟩ | ⟨m, hm, hmc⟩
        · by_cases hji : j = i
          · subst hji; simp [s', hact_i] at hjact
          · exact Or.inl ⟨j, by simpa [hnext_ne j hji] using hjc, by simpa [s', hji] using hjact⟩
        · exact Or.inr ⟨m, hm, hmc⟩

private theorem safraReachable_inv [NeZero N] {initActive : Fin N → Bool} {s : SafraState N}
    (hr : SafraReachable initActive s) : SafraInv s := by
  obtain ⟨tr, hmtr⟩ := hr
  exact LTS.mtrInv_of_trInv (safraInv_trInv (N := N)) _ tr s hmtr (safraInv_init initActive)

/-- **Safety of the improved Safra algorithm** (Theorem 1, Safety part, `main.tex:262,267`):
in every reachable configuration of Algorithms 1–4, whenever termination has been announced, the
underlying basic algorithm has terminated (all nodes are passive and no basic messages are in
transit). -/
theorem safra_safety [NeZero N] {initActive : Fin N → Bool} {s : SafraState N}
    (hr : SafraReachable initActive s) (hann : s.announced.isSome) :
    s.Terminated := by
  have hinv := safraReachable_inv hr
  cases hinit : s.initDone
  · exfalso; rw [(hinv.1 hinit).2.1] at hann; simp at hann
  · exact (hinv.2 hinit).2.1 hann

end SafetyProof

section LivenessProof

variable {N : ℕ}

/-- Set of nodes still holding a nonzero counter or non-white local black mark. -/
private def dirtyNodes (s : SafraState N) : Finset (Fin N) :=
  Finset.univ.filter fun i => (s.node i).count ≠ 0 ∨ (s.node i).black ≠ i

/-- Strictly decreasing drain potential (`≤ 2 * N + 1`) on reachable `Terminated` configurations
of Algorithms 1–4. -/
private def safraDrainMeasure (s : SafraState N) : ℕ :=
  if s.announced.isSome then 0
  else if s.initDone = false then 2 * N + 1
  else
    match s.token with
    | none => 0
    | some (p, tok) =>
      if hne : (dirtyNodes s).Nonempty then
        N + 1 + (dirtyNodes s).sup' hne (ringDist p)
      else
        ringDist p tok.black + 1

private theorem safraDrainMeasure_le (s : SafraState N) :
    safraDrainMeasure s ≤ 2 * N + 1 := by
  unfold safraDrainMeasure
  cases h1 : s.announced.isSome
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h2 : s.initDone
    · simp
    · simp only [Bool.true_eq_false, ↓reduceIte]
      cases htok : s.token with
      | none => simp
      | some pt =>
        rcases pt with ⟨p, tok⟩
        dsimp only
        by_cases hne : (dirtyNodes s).Nonempty
        · simp only [hne, ↓reduceDIte]
          have hsup : (dirtyNodes s).sup' hne (ringDist p) ≤ N - 1 := by
            refine Finset.sup'_le hne _ fun i _ => ?_
            have := ringDist_lt p i; omega
          omega
        · simp only [hne, ↓reduceDIte]
          have := ringDist_lt p tok.black; omega
  · simp

/-- Deadlock-freedom until announcement (Liveness ingredient for Theorem 1): a reachable
`Terminated` state of Algorithms 1–4 has no outgoing transitions iff termination has been
announced. -/
theorem safra_isTerminal_iff_announced_of_terminated [NeZero N] {initActive : Fin N → Bool}
    {s : SafraState N} (hr : SafraReachable initActive s) (hterm : s.Terminated) :
    (safraLTS N).IsTerminal s ↔ s.announced.isSome := by
  have hinv := safraReachable_inv hr
  constructor
  · intro hisT
    by_contra hnot
    have hann : s.announced = none := Option.not_isSome_iff_eq_none.mp hnot
    cases hinit : s.initDone
    · exact hisT .initSend s.initSendState
        (safraTr_initSend_iff.mpr ⟨⟨hinit, hterm.1 0, hann⟩, rfl⟩)
    · obtain ⟨p, tok, htok⟩ := (hinv.2 hinit).1 hann
      exact hisT (.recvToken p) (s.recvTokenState p tok)
        (safraTr_recvToken_iff.mpr ⟨tok, htok, hterm.1 p, hann, rfl⟩)
  · intro hann a s' htr
    obtain ⟨hctrl, _⟩ := hterm.step htr
    rcases hctrl with rfl | ⟨i, rfl⟩
    · obtain ⟨⟨_, _, hnone⟩, _⟩ := safraTr_initSend_iff.mp htr
      simp [hnone] at hann
    · obtain ⟨_, _, _, hnone, _⟩ := safraTr_recvToken_iff.mp htr
      simp [hnone] at hann

private theorem safraDrainMeasure_step_lt [NeZero N] {initActive : Fin N → Bool}
    {s s' : SafraState N} {a : SafraAction N}
    (hr : SafraReachable initActive s) (hterm : s.Terminated) (htr : (safraLTS N).Tr s a s') :
    safraDrainMeasure s' < safraDrainMeasure s := by
  have hinv := safraReachable_inv hr
  obtain ⟨hctrl, _⟩ := hterm.step htr
  rcases hctrl with rfl | ⟨p, rfl⟩
  · obtain ⟨⟨hf, _, hann⟩, rfl⟩ := safraTr_initSend_iff.mp htr
    have hms : safraDrainMeasure s = 2 * N + 1 := by
      simp [safraDrainMeasure, hann, hf]
    rw [hms]
    let s₁ := s.initSendState
    change safraDrainMeasure s₁ < 2 * N + 1
    have h1 : s₁.announced.isSome = false := by simp [s₁, hann]
    have h2 : s₁.initDone = true := rfl
    have htok1 : s₁.token = some (ringNext 0, ⟨(s.node 0).count, lastNode⟩) := rfl
    unfold safraDrainMeasure
    simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, Bool.true_eq_false, htok1]
    by_cases hne : (dirtyNodes s₁).Nonempty
    · simp only [hne, ↓reduceDIte]
      have hsup : (dirtyNodes s₁).sup' hne (ringDist (ringNext 0)) ≤ N - 1 := by
        refine Finset.sup'_le hne _ fun i _ => ?_
        have := ringDist_lt (ringNext 0) i; omega
      have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
      omega
    · simp only [hne, ↓reduceDIte]
      have := ringDist_lt (ringNext (0 : Fin N)) (lastNode (N := N))
      omega
  · obtain ⟨tok, htok, _, hann, rfl⟩ := safraTr_recvToken_iff.mp htr
    have ht : s.initDone = true := by
      cases hinit : s.initDone
      · exfalso; rw [(hinv.1 hinit).1] at htok; cases htok
      · rfl
    have hcons := (hinv.2 ht).2.2 p tok htok |>.2.2.2.1
    by_cases hcond : tok.count + (s.node p).count = 0 ∧ furthest p (s.node p).black tok.black = p
    · rw [SafraState.recvTokenState_of_announce s p tok hcond]
      let s_ann : SafraState N :=
        { node := Function.update s.node p { s.node p with black := p }
          basicMsgs := s.basicMsgs, token := none, initDone := s.initDone, announced := some p }
      have hm' : safraDrainMeasure s_ann = 0 := by
        simp [safraDrainMeasure, s_ann]
      change safraDrainMeasure s_ann < safraDrainMeasure s
      rw [hm']
      unfold safraDrainMeasure
      simp only [hann, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ht, Bool.true_eq_false,
        htok]
      split_ifs <;> omega
    · rw [SafraState.recvTokenState_of_forward s p tok hcond]
      let b' := furthest p (s.node p).black tok.black
      let tok' : SafraToken N :=
        { count := tok.count + (s.node p).count, black := furthest p b' (ringNext p) }
      let s' : SafraState N :=
        { node := Function.update s.node p
            { s.node p with count := 0, black := p, seq := (s.node p).seq + 1 }
          basicMsgs := s.basicMsgs
          token := some (ringNext p, tok')
          initDone := s.initDone
          announced := s.announced }
      change safraDrainMeasure s' < safraDrainMeasure s
      have hdirty_sub : dirtyNodes s' = (dirtyNodes s).erase p := by
        ext j
        by_cases hjp : j = p
        · subst hjp; simp [dirtyNodes, s']
        · simp [dirtyNodes, s', hjp]
      have hms : safraDrainMeasure s =
          if hne : (dirtyNodes s).Nonempty then
            N + 1 + (dirtyNodes s).sup' hne (ringDist p)
          else
            ringDist p tok.black + 1 := by
        simp [safraDrainMeasure, hann, ht, htok]
      have hms' : safraDrainMeasure s' =
          if hne' : (dirtyNodes s').Nonempty then
            N + 1 + (dirtyNodes s').sup' hne' (ringDist (ringNext p))
          else
            ringDist (ringNext p) tok'.black + 1 := by
        simp [safraDrainMeasure, s', hann, ht]
      rw [hms, hms']
      by_cases hne' : (dirtyNodes s').Nonempty <;> by_cases hne : (dirtyNodes s).Nonempty
      · simp only [hne', hne, ↓reduceDIte]
        have hsup_lt : (dirtyNodes s').sup' hne' (ringDist (ringNext p)) <
            (dirtyNodes s).sup' hne (ringDist p) := by
          obtain ⟨j, hj', hjeq⟩ := Finset.exists_mem_eq_sup' hne' (ringDist (ringNext p))
          rw [hjeq]
          rw [hdirty_sub] at hj'
          have hjp : j ≠ p := Finset.ne_of_mem_erase hj'
          have hjs : j ∈ dirtyNodes s := Finset.mem_of_mem_erase hj'
          have hd_step := ringDist_ringNext_left (i := p) hjp
          have hle := Finset.le_sup' (f := ringDist p) hjs
          omega
        omega
      · exfalso
        obtain ⟨j, hj'⟩ := hne'
        rw [hdirty_sub] at hj'
        exact hne ⟨j, Finset.mem_of_mem_erase hj'⟩
      · simp only [hne', hne, ↓reduceDIte]
        have := ringDist_lt (ringNext p) tok'.black
        omega
      · simp only [hne', hne, ↓reduceDIte]
        have hall_clean : ∀ j : Fin N, (s.node j).count = 0 ∧ (s.node j).black = j := by
          intro j
          by_contra hnot
          have hj : j ∈ dirtyNodes s := by
            simp only [dirtyNodes, Finset.mem_filter, Finset.mem_univ, true_and]
            tauto
          exact hne ⟨j, hj⟩
        have hsum_zero : ∑ j : Fin N, (s.node j).count = 0 :=
          Finset.sum_eq_zero fun j _ => (hall_clean j).1
        have htok0 : tok.count = 0 := by
          rw [hsum_zero, add_zero, hterm.2, Multiset.card_zero] at hcons
          exact hcons
        have hnewcnt0 : tok.count + (s.node p).count = 0 := by
          rw [htok0, (hall_clean p).1, add_zero]
        have hb'_eq : b' = tok.black := by
          simp [b', (hall_clean p).2]
        have htok_ne_p : tok.black ≠ p := fun heq =>
          hcond ⟨hnewcnt0, by change b' = p; rw [hb'_eq, heq]⟩
        have hN2 : 2 ≤ N := by
          by_contra hlt
          exact htok_ne_p (Fin.ext (by have := tok.black.isLt; have := p.isLt; omega))
        have htok'_blk : tok'.black = tok.black := by
          apply ringDist_injective p
          simp only [tok', hb'_eq, ringDist_furthest, ringDist_ringNext hN2 p]
          exact max_eq_left ((ringDist_pos_iff p tok.black).mpr htok_ne_p)
        rw [htok'_blk]
        have hstep_d := ringDist_ringNext_left (i := p) htok_ne_p
        omega

private theorem safra_terminated_drain_measure [NeZero N] {initActive : Fin N → Bool}
    {s s' : SafraState N} {tr : List (SafraAction N)}
    (hr : SafraReachable initActive s) (hterm : s.Terminated)
    (hmtr : (safraLTS N).MTr s tr s') :
    tr.length + safraDrainMeasure s' ≤ safraDrainMeasure s := by
  induction hmtr with
  | refl => simp
  | stepL htr _ ih =>
    have hlt := safraDrainMeasure_step_lt hr hterm htr
    have hrest := ih (hr.step htr) (hterm.step htr).2
    simp only [List.length_cons]
    omega

/-- Every execution trace starting from a reachable `Terminated` state of Algorithms 1–4 has length
at most `2 * N + 1`. -/
theorem safra_terminated_drain_steps [NeZero N] {initActive : Fin N → Bool}
    {s s' : SafraState N} {tr : List (SafraAction N)}
    (hr : SafraReachable initActive s) (hterm : s.Terminated)
    (hmtr : (safraLTS N).MTr s tr s') :
    tr.length ≤ 2 * N + 1 := by
  have h1 := safra_terminated_drain_measure hr hterm hmtr
  have h2 := safraDrainMeasure_le s
  omega

/-- **Liveness of the improved Safra algorithm (all maximal executions)** (Theorem 1, Liveness
part, `main.tex:262,265`): any maximal finite execution starting from a reachable `Terminated`
state announces termination within at most `2 * N + 1` steps. -/
theorem safra_liveness_all_maximal [NeZero N] {initActive : Fin N → Bool}
    {s s' : SafraState N} {tr : List (SafraAction N)}
    (hr : SafraReachable initActive s) (hterm : s.Terminated)
    (hmtr : (safraLTS N).MTr s tr s') (hmax : (safraLTS N).IsTerminal s') :
    tr.length ≤ 2 * N + 1 ∧ s'.announced.isSome := by
  have hlen := safra_terminated_drain_steps hr hterm hmtr
  have hann := (safra_isTerminal_iff_announced_of_terminated (hr.mtr hmtr) (hterm.mtr hmtr)).mp hmax
  exact ⟨hlen, hann⟩

/-- **Liveness of the improved Safra algorithm (existence of bounded announcing run)** (Theorem 1,
Liveness part, `main.tex:262,265`): from any reachable `Terminated` state, termination is announced
within at most `2 * N + 1` steps. -/
theorem safra_liveness_bounded [NeZero N] {initActive : Fin N → Bool} {s : SafraState N}
    (hr : SafraReachable initActive s) (hterm : s.Terminated) :
    ∃ tr s', (safraLTS N).MTr s tr s' ∧ tr.length ≤ 2 * N + 1 ∧ s'.announced.isSome := by
  suffices h : ∀ k, ∀ {u : SafraState N}, SafraReachable initActive u → u.Terminated →
      safraDrainMeasure u ≤ k →
      ∃ tr u', (safraLTS N).MTr u tr u' ∧ tr.length ≤ k ∧ u'.announced.isSome from
    h (2 * N + 1) hr hterm (safraDrainMeasure_le s)
  intro k
  induction k with
  | zero =>
    intro u hru htu hmu
    by_cases hann : u.announced.isSome
    · exact ⟨[], u, .refl, Nat.zero_le 0, hann⟩
    · exfalso
      have hnotT : ¬ (safraLTS N).IsTerminal u := fun ht =>
        hann ((safra_isTerminal_iff_announced_of_terminated hru htu).mp ht)
      have ⟨a, u', htr⟩ : ∃ a u', (safraLTS N).Tr u a u' := by
        by_contra hall; exact hnotT fun a u' h => hall ⟨a, u', h⟩
      have hlt := safraDrainMeasure_step_lt hru htu htr
      omega
  | succ k ih =>
    intro u hru htu hmu
    by_cases hann : u.announced.isSome
    · exact ⟨[], u, .refl, Nat.zero_le _, hann⟩
    · have hnotT : ¬ (safraLTS N).IsTerminal u := fun ht =>
        hann ((safra_isTerminal_iff_announced_of_terminated hru htu).mp ht)
      have ⟨a, u₁, htr⟩ : ∃ a u₁, (safraLTS N).Tr u a u₁ := by
        by_contra hall; exact hnotT fun a u₁ h => hall ⟨a, u₁, h⟩
      have hlt := safraDrainMeasure_step_lt hru htu htr
      obtain ⟨tr, u', hmtr, hlen, hann'⟩ := ih (hru.step htr) (htu.step htr).2 (by omega)
      exact ⟨a :: tr, u', .stepL htr hmtr, by simp only [List.length_cons]; omega, hann'⟩

/-- **Theorem 1** (`main.tex:262`): *The improved Safra's algorithm is a correct termination
detection algorithm.* For every ring size `N ≥ 1` and arbitrary initial active node configuration
`initActive`:
1. **Safety**: every reachable state in which termination has been announced is `Terminated`.
2. **Liveness**: from every reachable `Terminated` state, every execution has length `≤ 2 * N + 1`,
   every maximal execution announces termination within `≤ 2 * N + 1` steps, and an announcing
   execution of length `≤ 2 * N + 1` always exists. -/
theorem improved_safra_correct [NeZero N] (initActive : Fin N → Bool) :
    (∀ s, SafraReachable initActive s → s.announced.isSome → s.Terminated) ∧
    (∀ s, SafraReachable initActive s → s.Terminated →
      (∀ tr s', (safraLTS N).MTr s tr s' → (safraLTS N).IsTerminal s' →
        tr.length ≤ 2 * N + 1 ∧ s'.announced.isSome) ∧
      (∃ tr s', (safraLTS N).MTr s tr s' ∧ tr.length ≤ 2 * N + 1 ∧ s'.announced.isSome)) :=
  ⟨fun _ hr hann => safra_safety hr hann,
   fun _ hr hterm =>
     ⟨fun _ _ hmtr hmax => safra_liveness_all_maximal hr hterm hmtr hmax,
      safra_liveness_bounded hr hterm⟩⟩

end LivenessProof

section WitnessesAndDemirbasArora

/-- Unconditional intended-domain non-vacuity witness for Theorem 1 (`improved_safra_correct`) on a
3-node ring with multiple basic messages exchanged before termination and announcement. -/
theorem improved_safra_nonvacuity :
    ∃ s : SafraState 3,
      SafraReachable (fun i => decide (i = 2)) s ∧ s.announced = some 1 ∧ s.Terminated := by
  obtain ⟨s, hmtr, hann, hterm⟩ := example1_fs_run
  exact ⟨s, ⟨example1Trace, hmtr⟩, hann, hterm⟩

/-- Buggy `ReceiveBasicMessage` transition omitting the second disjunct `j > i ∧ seq_m = seq_i`
(as in `[DemAro00]`, noted at `main.tex:158,258`). -/
@[expose]
def demAroRecvBasicState {N : ℕ} (s : SafraState N) (src dst : Fin N) (mSeq : ℕ) :
    SafraState N :=
  let nd := s.node dst
  let newBlack :=
    if mSeq = nd.seq + 1 then furthest dst nd.black src else nd.black
  { node := Function.update s.node dst
      { nd with active := true, black := newBlack, count := nd.count - 1 }
    basicMsgs := s.basicMsgs.erase ⟨src, dst, mSeq⟩
    token := s.token
    initDone := s.initDone
    announced := s.announced }

/-- Single-step evaluator for the `[DemAro00]` variant omitting `(j > i ∧ seq_m = seq_i)`. -/
@[expose]
def demAroStep? {N : ℕ} [NeZero N] (s : SafraState N) : SafraAction N → Option (SafraState N)
  | .recvBasic src dst mSeq =>
    if ⟨src, dst, mSeq⟩ ∈ s.basicMsgs then some (demAroRecvBasicState s src dst mSeq) else none
  | a => safraStep? s a

/-- Counterexample confirming `main.tex:158,258`: omitting the second disjunct
`(j > i ∧ seq_m = seq_i)` in `ReceiveBasicMessage` allows erroneous termination announcement at
node `0` on a 3-node ring while node `1` is still active (`¬ s.Terminated`). -/
theorem demirbas_arora_omission_counterexample :
    ∃ s : SafraState 3,
      ([ SafraAction.sendBasic 2 1,
         .becomePassive 2,
         .initSend,
         .recvToken 1,
         .recvToken 2,
         .recvBasic 2 1 0,
         .sendBasic 1 0,
         .recvBasic 1 0 1,
         .becomePassive 0,
         .recvToken 0 ].foldlM demAroStep? (safraInitState (fun i => decide (i = 2)))) = some s ∧
        s.announced = some 0 ∧ ¬ s.Terminated := by
  let s₀ : SafraState 3 := safraInitState (fun i => decide (i = 2))
  let tr : List (SafraAction 3) :=
    [ .sendBasic 2 1, .becomePassive 2, .initSend, .recvToken 1, .recvToken 2,
      .recvBasic 2 1 0, .sendBasic 1 0, .recvBasic 1 0 1, .becomePassive 0, .recvToken 0 ]
  have hrun : (tr.foldlM demAroStep? s₀).isSome := by decide
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hrun
  refine ⟨s, hs, ?_, ?_⟩
  · have hcheck : (tr.foldlM demAroStep? s₀).map (fun st => st.announced) = some (some 0) := by
      decide
    rw [hs] at hcheck
    exact Option.some.inj hcheck
  · have hcheck : (tr.foldlM demAroStep? s₀).map (fun st => decide st.Terminated) = some false := by
      decide
    rw [hs] at hcheck
    exact of_decide_eq_false (Option.some.inj hcheck)

end WitnessesAndDemirbasArora

end Papers.arxiv_2602_00272
