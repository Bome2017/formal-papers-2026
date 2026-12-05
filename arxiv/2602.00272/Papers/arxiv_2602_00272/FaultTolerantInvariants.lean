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

public import Papers.arxiv_2602_00272.FaultTolerantSafra
public import Papers.arxiv_2602_00272.ImprovedSafraCorrectness
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Filter

/-!
# Structural Invariants and Conservation Laws for Fault-Tolerant Safra

This module establishes the ghost-free foundational invariants for Algorithms 5–10
(`Papers.arxiv_2602_00272.FaultTolerantSafra`) needed for both the Safety and Liveness parts of
**Theorem 2** (`main.tex:519-534`) in Wan Fokkink, Georgios Karlos, and Andy S. Tatman,
*A Fault-Tolerant Version of Safra's Termination Detection Algorithm* (`arXiv:2602.00272`).

## Main definitions

* `Papers.arxiv_2602_00272.FTState.nodeNext`, `Papers.arxiv_2602_00272.FTState.tokProg`:
  global progress coordinates `seq_i * N + i` and `(seq_t - 1) * N + dst`.
* `Papers.arxiv_2602_00272.FTState.nodeHorizon`, `Papers.arxiv_2602_00272.FTState.tokHorizon`:
  local and token black horizons.
* `Papers.arxiv_2602_00272.FTState.IsCurrentTok`: active (non-stale) in-transit token targeting
  an alive node at its current progress coordinate.
* `Papers.arxiv_2602_00272.FTState.cutSum`, `Papers.arxiv_2602_00272.FTState.cutExcess`:
  cutoff sum and excess over an excluded crashed set `C`.
* `Papers.arxiv_2602_00272.FTBaseInv`: bundled structural invariant comprising failure-detector
  soundness, `next_i` ring-skip invariant, `lastTok` sequence consistency, sequence-number window,
  token progress bound, pairwise message conservation, and token-recovery liveness invariant.

## Main results

* `Papers.arxiv_2602_00272.ftReachable_baseInv`: every reachable configuration of `ftLTS N`
  satisfies `FTBaseInv`.
* `Papers.arxiv_2602_00272.FTBaseInv.sum_count_eq_card_basicMsgs`: exact conservation over any
  subset `U` whose nodes have not placed one another into `knownCrashed`.
* `Papers.arxiv_2602_00272.FTBaseInv.offending_of_nodeNext_lt_sendProgress`: exact
  characterization of offending basic messages in the crash-prone ring.
-/

public section

namespace Papers.arxiv_2602_00272

open Cslib

section FTProgressDefs

variable {N : ℕ}

/-- Next token-visit progress index `seq_i * N + i` of node `i`. -/
@[expose]
def FTState.nodeNext (s : FTState N) (i : Fin N) : ℕ :=
  (s.node i).seq * N + i.val

/-- Progress index `(seq_t - 1) * N + dst` of a token addressed to `dst`. -/
@[expose]
def FTState.tokProg (dst : Fin N) (tok : FTToken N) : ℕ :=
  (tok.seq - 1) * N + dst.val

/-- Local black horizon `nodeNext i + ringDist i black_i` of node `i`. -/
@[expose]
def FTState.nodeHorizon (s : FTState N) (i : Fin N) : ℕ :=
  s.nodeNext i + ringDist i (s.node i).black

/-- Token black horizon `tokProg dst tok + ringDist dst tok.black`. -/
@[expose]
def FTState.tokHorizon (dst : Fin N) (tok : FTToken N) : ℕ :=
  FTState.tokProg dst tok + ringDist dst tok.black

/-- A token `(dst, tok)` is current (active, non-stale) when `dst` is alive and `tok` matches
`dst`'s current progress coordinate (`tok.seq = seq_dst + 1`). -/
@[expose]
def FTState.IsCurrentTok (s : FTState N) (dst : Fin N) (tok : FTToken N) : Prop :=
  dst ∉ s.crashed ∧ FTState.tokProg dst tok = s.nodeNext dst

/-- Cutoff sum of token counts (for nodes with `nodeNext > c`) and current local row sums (for
nodes with `nodeNext ≤ c`), restricted to `U = Finset.univ \ C`. -/
@[expose]
def FTState.cutSum (s : FTState N) (tok : FTToken N) (C : Finset (Fin N)) (c : ℕ) : ℤ :=
  let U := Finset.univ \ C
  (∑ j ∈ U.filter (fun j => c < s.nodeNext j), tok.count j) +
    (∑ j ∈ U.filter (fun j => s.nodeNext j ≤ c), ∑ u ∈ U, (s.node j).count u)

/-- Cutoff excess `cutSum - |{m ∈ basicMsgs | m.src ∈ U ∧ m.dst ∈ U ∧ m.sendProgress ≤ c}|`. -/
@[expose]
def FTState.cutExcess (s : FTState N) (tok : FTToken N) (C : Finset (Fin N)) (c : ℕ) : ℤ :=
  s.cutSum tok C c -
    ((s.basicMsgs.filter (fun m => m.src ∉ C ∧ m.dst ∉ C ∧ m.sendProgress ≤ c)).card : ℤ)

theorem FTState.nodeNext_eq_seq_mul_add (s : FTState N) (i : Fin N) :
    s.nodeNext i = (s.node i).seq * N + i.val := rfl

theorem FTState.tokProg_eq_pred_mul_add (dst : Fin N) (tok : FTToken N) :
    FTState.tokProg dst tok = (tok.seq - 1) * N + dst.val := rfl

theorem FTState.nodeHorizon_eq_add_ringDist (s : FTState N) (i : Fin N) :
    s.nodeHorizon i = s.nodeNext i + ringDist i (s.node i).black := rfl

theorem FTState.tokHorizon_eq_add_ringDist (dst : Fin N) (tok : FTToken N) :
    FTState.tokHorizon dst tok = FTState.tokProg dst tok + ringDist dst tok.black := rfl

theorem FTState.isCurrentTok_iff (s : FTState N) (dst : Fin N) (tok : FTToken N) :
    s.IsCurrentTok dst tok ↔ dst ∉ s.crashed ∧ FTState.tokProg dst tok = s.nodeNext dst := Iff.rfl

theorem FTState.cutSum_eq_sum_add_sum (s : FTState N) (tok : FTToken N)
    (C : Finset (Fin N)) (c : ℕ) :
    s.cutSum tok C c =
      (∑ j ∈ (Finset.univ \ C).filter (fun j => c < s.nodeNext j), tok.count j) +
        (∑ j ∈ (Finset.univ \ C).filter (fun j => s.nodeNext j ≤ c),
          ∑ u ∈ Finset.univ \ C, (s.node j).count u) := rfl

theorem FTState.cutExcess_eq_cutSum_sub (s : FTState N) (tok : FTToken N)
    (C : Finset (Fin N)) (c : ℕ) :
    s.cutExcess tok C c =
      s.cutSum tok C c -
        ((s.basicMsgs.filter (fun m => m.src ∉ C ∧ m.dst ∉ C ∧ m.sendProgress ≤ c)).card : ℤ) :=
  rfl

/-- Foundational structural invariant for Algorithms 5–10. -/
structure FTBaseInv [NeZero N] (s : FTState N) : Prop where
  /-- Every locally known or pending-report crashed node has actually crashed. -/
  known_sub_crashed : ∀ i : Fin N, (s.node i).knownCrashed ∪ (s.node i).report ⊆ s.crashed
  /-- `Crashed_i` and `Report_i` are disjoint at every node. -/
  disjoint_known_report : ∀ i : Fin N, Disjoint (s.node i).knownCrashed (s.node i).report
  /-- Every crashed node carried in `lastTok_i` is already in `Crashed_i ∪ Report_i`. -/
  lastTok_crashed_sub : ∀ i : Fin N,
    (s.node i).lastTok.crashed ⊆ (s.node i).knownCrashed ∪ (s.node i).report
  /-- Every crashed node carried in an in-transit token has actually crashed. -/
  tok_crashed_sub : ∀ p ∈ s.tokens, p.2.crashed ⊆ s.crashed
  /-- No node ever places itself into `Crashed_i ∪ Report_i`. -/
  self_notMem_known : ∀ i : Fin N, i ∉ (s.node i).knownCrashed ∪ (s.node i).report
  /-- Prior to announcement, `next_i` never lies in `Crashed_i ∪ Report_i`. -/
  next_notMem_known : s.announced = none →
    ∀ i : Fin N, (s.node i).next ∉ (s.node i).knownCrashed ∪ (s.node i).report
  /-- Every node strictly clockwise between `i` and `next_i` lies in `Crashed_i ∪ Report_i`. -/
  next_between_mem : ∀ i x : Fin N,
    RingBetween i (s.node i).next x → x ∈ (s.node i).knownCrashed ∪ (s.node i).report
  /-- If `next_i = i`, every other node lies in `Crashed_i ∪ Report_i`. -/
  next_eq_self_all : ∀ i : Fin N,
    (s.node i).next = i → ∀ x : Fin N, x ≠ i → x ∈ (s.node i).knownCrashed ∪ (s.node i).report
  /-- Stored `lastTok.seq` matches `seq_i + (if next_i < i then 1 else 0)` when `seq_i > 0` and
  `next_i ≠ i`. -/
  lastTok_seq_eq : ∀ i : Fin N,
    0 < (s.node i).seq → (s.node i).next ≠ i →
      (s.node i).lastTok.seq = (s.node i).seq + if (s.node i).next < i then 1 else 0
  /-- Before forwarding any token (and prior to announcement), `Crashed_i = ∅`. -/
  seq_zero_known : ∀ i : Fin N,
    (s.node i).seq = 0 → s.announced = none → (s.node i).knownCrashed = ∅
  /-- Sequence-number window: every node's progress is strictly below `nodeNext a + N` for every
  alive node `a`. -/
  progress_window : ∀ i a : Fin N, a ∉ s.crashed → s.nodeNext i < s.nodeNext a + N
  /-- Every in-transit token has `seq ≥ 1` and progress at most `nodeNext a` for every alive `a`.
  -/
  tok_progress_le : ∀ p ∈ s.tokens,
    1 ≤ p.2.seq ∧ ∀ a : Fin N, a ∉ s.crashed → FTState.tokProg p.1 p.2 ≤ s.nodeNext a
  /-- Diagonal peer counters are identically zero (`main.tex:283`). -/
  count_diag : ∀ i : Fin N, (s.node i).count i = 0
  /-- In-flight basic messages link distinct nodes and satisfy `sendProgress ≤ nodeNext src`. -/
  basicMsg_ok : ∀ m ∈ s.basicMsgs, m.src ≠ m.dst ∧ m.sendProgress ≤ s.nodeNext m.src
  /-- Pairwise message conservation between any distinct pair `i ≠ j` that have not excluded each
  other in `knownCrashed`. -/
  pair_conservation : ∀ i j : Fin N, i ≠ j →
    j ∉ (s.node i).knownCrashed → i ∉ (s.node j).knownCrashed →
      (s.node i).count j + (s.node j).count i =
        ((s.basicMsgs.filter fun m =>
          (m.src = i ∧ m.dst = j) ∨ (m.src = j ∧ m.dst = i)).card : ℤ)
  /-- Token-recovery liveness invariant: whenever no announcement has occurred and at least two
  nodes are alive, for the alive minimizer `p` and alive maximizer `x` of `nodeNext`, either a
  current token is in transit to `p` or `x`'s successor has not yet caught up to `p`. -/
  token_recovery : s.announced = none →
    ∀ p x : Fin N, p ∉ s.crashed → x ∉ s.crashed → p ≠ x →
      (∀ a : Fin N, a ∉ s.crashed → s.nodeNext p ≤ s.nodeNext a) →
      (∀ a : Fin N, a ∉ s.crashed → s.nodeNext a ≤ s.nodeNext x) →
      (∃ tok : FTToken N, (p, tok) ∈ s.tokens ∧ FTState.tokProg p tok = s.nodeNext p) ∨
        (s.node x).next ≠ p

end FTProgressDefs

section FTBaseCorollaries

variable {N : ℕ}

/-- Equality of `nodeNext` implies equality of node IDs (since `i = nodeNext i mod N`). -/
theorem ftNodeNext_injective_mod {s : FTState N} {i j : Fin N}
    (h : s.nodeNext i = s.nodeNext j) : i = j := by
  unfold FTState.nodeNext at h
  have hmod := congrArg (· % N) h
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
  exact Fin.ext hmod

/-- `tokProg dst tok = nodeNext dst` (with `1 ≤ tok.seq`) is equivalent to `tok.seq = seq_dst + 1`.
-/
theorem ftTokProg_eq_nodeNext_iff [NeZero N] {s : FTState N} {dst : Fin N} {tok : FTToken N}
    (hseq1 : 1 ≤ tok.seq) :
    FTState.tokProg dst tok = s.nodeNext dst ↔ tok.seq = (s.node dst).seq + 1 := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  unfold FTState.tokProg FTState.nodeNext
  constructor
  · intro h
    have hmul : (tok.seq - 1) * N = (s.node dst).seq * N := by omega
    have hsub := Nat.mul_right_cancel hNpos hmul
    omega
  · intro h
    rw [h, Nat.add_sub_cancel]

/-- Adding `ringDist i j` to `nodeNext i` yields the token progress of a token forwarded from `i`
to `j` with `seq = (seq_i + 1) + (if j < i then 1 else 0)`. -/
theorem ftTokProg_forward (s : FTState N) (i j : Fin N) (tok : FTToken N)
    (hseq : tok.seq = (s.node i).seq + 1) (ct : Finset (Fin N)) (cnt : Fin N → ℤ) (blk : Fin N) :
    FTState.tokProg j
        { count := cnt, black := blk,
          seq := if j < i then tok.seq + 1 else tok.seq, crashed := ct } =
      s.nodeNext i + ringDist i j := by
  unfold FTState.tokProg FTState.nodeNext
  rw [progress_add_ringDist i j (s.node i).seq]
  by_cases hlt : j < i
  · simp [hlt, hseq]
  · simp [hlt, hseq]

/-- Exact clockwise distance formula between two nodes within the sequence-number window. -/
theorem ftNodeNext_eq_add_ringDist {s : FTState N} {a b : Fin N}
    (hle : s.nodeNext a ≤ s.nodeNext b) (hlt : s.nodeNext b < s.nodeNext a + N) :
    s.nodeNext b = s.nodeNext a + ringDist a b := by
  unfold FTState.nodeNext at hle hlt ⊢
  have ha := a.isLt
  have hb := b.isLt
  by_cases hab : a.val ≤ b.val
  · have hseq : (s.node b).seq = (s.node a).seq := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h1 | h2
      · have : (s.node b).seq + 1 ≤ (s.node a).seq := h1
        have := Nat.mul_le_mul_right N this
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      · have : (s.node a).seq + 1 ≤ (s.node b).seq := h2
        have := Nat.mul_le_mul_right N this
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
    rw [ringDist_of_le hab, hseq]
    omega
  · have hseq : (s.node b).seq = (s.node a).seq + 1 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h1 | h2
      · have : (s.node b).seq ≤ (s.node a).seq := Nat.le_of_lt_succ h1
        have := Nat.mul_le_mul_right N this
        omega
      · have : (s.node a).seq + 2 ≤ (s.node b).seq := h2
        have := Nat.mul_le_mul_right N this
        rw [Nat.add_mul] at this
        omega
    rw [ringDist_of_gt (Nat.lt_of_not_le hab), hseq, Nat.add_mul, Nat.one_mul]
    omega

/-- Offending-message characterization in the crash-prone ring: whenever an in-flight basic message
`m` satisfies `nodeNext m.dst < m.sendProgress` and `m.dst` is alive, `isOffending` evaluates to
`true` and `nodeNext m.dst + ringDist m.dst m.src = m.sendProgress`. -/
theorem FTBaseInv.offending_of_nodeNext_lt_sendProgress [NeZero N] {s : FTState N}
    (hinv : FTBaseInv s) {m : BasicMsg N} (hm : m ∈ s.basicMsgs) (hdst : m.dst ∉ s.crashed)
    (hlt : s.nodeNext m.dst < m.sendProgress) :
    SafraState.isOffending m.dst m.src (s.node m.dst).seq m.seq = true ∧
      s.nodeNext m.dst + ringDist m.dst m.src = m.sendProgress := by
  have hsrc_le := (hinv.basicMsg_ok m hm).2
  have hsrc_lt := hinv.progress_window m.src m.dst hdst
  have hbound : m.sendProgress < s.nodeNext m.dst + N := by omega
  unfold FTState.nodeNext at hlt hbound ⊢
  rw [BasicMsg.sendProgress_eq] at hlt hbound ⊢
  have hsrc_ltN := m.src.isLt
  have hdst_ltN := m.dst.isLt
  by_cases hgt : m.dst.val < m.src.val
  · have hmseq : m.seq = (s.node m.dst).seq := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h1 | h2
      · have : m.seq + 1 ≤ (s.node m.dst).seq := h1
        have := Nat.mul_le_mul_right N this
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      · have : (s.node m.dst).seq + 1 ≤ m.seq := h2
        have := Nat.mul_le_mul_right N this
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
        have := Nat.mul_le_mul_right N this
        omega
      · have : (s.node m.dst).seq + 2 ≤ m.seq := h2
        have := Nat.mul_le_mul_right N this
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

private theorem card_filter_disj_pair {α : Type*} (M : Multiset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (hdisj : ∀ a ∈ M, ¬ (p a ∧ q a)) :
    (M.filter fun a => p a ∨ q a).card = (M.filter p).card + (M.filter q).card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hdisj_s : ∀ b ∈ s, ¬ (p b ∧ q b) := fun b hb => hdisj b (Multiset.mem_cons_of_mem hb)
    have hdisj_a := hdisj a (Multiset.mem_cons_self a s)
    simp only [Multiset.filter_cons]
    have ihs := ih hdisj_s
    by_cases hp : p a <;> by_cases hq : q a
    · exact absurd ⟨hp, hq⟩ hdisj_a
    · simp only [hp, hq, true_or, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, zero_add]
      omega
    · simp only [hp, hq, or_true, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, zero_add]
      omega
    · simp only [hp, hq, or_self, ↓reduceIte, zero_add]; exact ihs

private theorem card_filter_finset_sum {α β : Type*} [DecidableEq β] (M : Multiset α)
    (S : Finset β) (f : α → β) :
    (M.filter fun a => f a ∈ S).card = ∑ b ∈ S, (M.filter fun a => f a = b).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, ← ih]
    have hfilt : (M.filter fun a => f a ∈ insert b S) =
        M.filter fun a => f a = b ∨ f a ∈ S := by
      congr 1; funext a; simp [Finset.mem_insert]
    rw [hfilt]
    exact card_filter_disj_pair M (fun a => f a = b) (fun a => f a ∈ S) fun a _ ⟨h1, h2⟩ =>
      hb (h1 ▸ h2)

/-- Exact conservation of per-peer counters over any subset `U ⊆ Fin N` whose members do not have
each other in `knownCrashed`: `∑ i ∈ U, ∑ j ∈ U, count_i^j = |{m ∈ basicMsgs | src ∈ U ∧ dst ∈ U}|`.
-/
theorem FTBaseInv.sum_count_eq_card_basicMsgs [NeZero N] {s : FTState N} (hinv : FTBaseInv s)
    (U : Finset (Fin N)) (hU : ∀ i ∈ U, ∀ j ∈ U, j ∉ (s.node i).knownCrashed) :
    ∑ i ∈ U, ∑ j ∈ U, (s.node i).count j =
      ((s.basicMsgs.filter fun m => m.src ∈ U ∧ m.dst ∈ U).card : ℤ) := by
  have htwo : ∀ x : ℤ, 2 * x = x + x := fun x => by omega
  have h2 : 2 * (∑ i ∈ U, ∑ j ∈ U, (s.node i).count j) =
      ∑ i ∈ U, ∑ j ∈ U, ((s.node i).count j + (s.node j).count i) := by
    rw [htwo]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
  have hpair : ∀ i ∈ U, ∀ j ∈ U,
      (s.node i).count j + (s.node j).count i =
        ((s.basicMsgs.filter fun m => m.src = i ∧ m.dst = j).card : ℤ) +
          ((s.basicMsgs.filter fun m => m.src = j ∧ m.dst = i).card : ℤ) := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij
      rw [hinv.count_diag i, add_zero]
      have h0 : (s.basicMsgs.filter fun m => m.src = i ∧ m.dst = i).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro m hm ⟨h1, h2⟩
        exact (hinv.basicMsg_ok m hm).1 (h1.trans h2.symm)
      simp [h0]
    · rw [hinv.pair_conservation i j hij (hU i hi j hj) (hU j hj i hi)]
      have hdisj := card_filter_disj_pair s.basicMsgs
        (fun m => m.src = i ∧ m.dst = j) (fun m => m.src = j ∧ m.dst = i)
        fun m _ ⟨⟨h1, _⟩, ⟨h3, _⟩⟩ => hij (h1.symm.trans h3)
      rw [hdisj]; push_cast; rfl
  have hsum_eq : ∑ i ∈ U, ∑ j ∈ U, ((s.node i).count j + (s.node j).count i) =
      2 * ∑ i ∈ U, ∑ j ∈ U, ((s.basicMsgs.filter fun m => m.src = i ∧ m.dst = j).card : ℤ) := by
    calc ∑ i ∈ U, ∑ j ∈ U, ((s.node i).count j + (s.node j).count i)
        = ∑ i ∈ U, ∑ j ∈ U, (((s.basicMsgs.filter fun m => m.src = i ∧ m.dst = j).card : ℤ) +
            ((s.basicMsgs.filter fun m => m.src = j ∧ m.dst = i).card : ℤ)) :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpair i hi j hj
      _ = (∑ i ∈ U, ∑ j ∈ U, ((s.basicMsgs.filter fun m => m.src = i ∧ m.dst = j).card : ℤ)) +
            (∑ i ∈ U, ∑ j ∈ U, ((s.basicMsgs.filter fun m => m.src = j ∧ m.dst = i).card : ℤ)) := by
          simp only [Finset.sum_add_distrib]
      _ = 2 * ∑ i ∈ U, ∑ j ∈ U, ((s.basicMsgs.filter fun m => m.src = i ∧ m.dst = j).card : ℤ) := by
          rw [htwo]; congr 1; exact Finset.sum_comm
  have hcard_eq : (s.basicMsgs.filter fun m => m.src ∈ U ∧ m.dst ∈ U).card =
      ∑ i ∈ U, ∑ j ∈ U, (s.basicMsgs.filter fun m => m.src = i ∧ m.dst = j).card := by
    have hstep1 : (s.basicMsgs.filter fun m => m.src ∈ U ∧ m.dst ∈ U) =
        (s.basicMsgs.filter fun m => m.dst ∈ U).filter fun m => m.src ∈ U := by
      rw [Multiset.filter_filter]
    rw [hstep1, card_filter_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hstep2 : ((s.basicMsgs.filter fun m => m.dst ∈ U).filter fun m => m.src = i) =
        (s.basicMsgs.filter fun m => m.src = i).filter fun m => m.dst ∈ U := by
      rw [Multiset.filter_filter, Multiset.filter_filter]; congr 1; funext m; simp [and_comm]
    rw [hstep2, card_filter_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Multiset.filter_filter]; congr 2; funext m; simp [and_comm]
  have hcast : ((s.basicMsgs.filter fun m => m.src ∈ U ∧ m.dst ∈ U).card : ℤ) =
      ∑ i ∈ U, ∑ j ∈ U, ((s.basicMsgs.filter fun m => m.src = i ∧ m.dst = j).card : ℤ) := by
    rw [hcard_eq]; simp only [Nat.cast_sum]
  omega

end FTBaseCorollaries

section FTBaseInvProof

variable {N : ℕ}

/-- Pointwise preservation helper for single-node `Function.update` goals. -/
private theorem ftNode_upd_all {P : Fin N → FTNodeState N → Prop} {s : FTState N}
    {i : Fin N} {nd' : FTNodeState N}
    (hi : P i nd') (hall : ∀ k : Fin N, P k (s.node k)) (k : Fin N) :
    P k (Function.update s.node i nd' k) := by
  by_cases hk : k = i
  · subst hk; simpa using hi
  · simpa [hk] using hall k

/-- The initial configuration `ftInitState initActive` satisfies `FTBaseInv`. -/
theorem ftBaseInv_init [NeZero N] (initActive : Fin N → Bool) :
    FTBaseInv (ftInitState initActive) := by
  refine
    { known_sub_crashed := fun _ => by simp
      disjoint_known_report := fun _ => by simp
      lastTok_crashed_sub := fun _ => by simp
      tok_crashed_sub := fun p hp => by
        simp only [ftInitState_tokens, Multiset.mem_singleton] at hp
        subst hp; simp
      self_notMem_known := fun _ => by simp
      next_notMem_known := fun _ _ => by simp
      next_between_mem := fun i x hx => by
        rw [ringBetween_iff] at hx; simp only [ftInitState_node] at hx
        rcases eq_or_ne N 1 with hN1 | hNne1
        · have hx0 : x = i := Fin.ext (by have := x.isLt; have := i.isLt; omega)
          subst hx0; simp at hx
        · have hN2 : 2 ≤ N := by have := Nat.pos_of_ne_zero (NeZero.ne N); omega
          rw [ringDist_ringNext hN2 i] at hx; omega
      next_eq_self_all := fun i hself x hxne => by
        simp only [ftInitState_node] at hself; exfalso
        rcases eq_or_ne N 1 with hN1 | hNne1
        · exact hxne (Fin.ext (by have := x.isLt; have := i.isLt; omega))
        · have hN2 : 2 ≤ N := by have := Nat.pos_of_ne_zero (NeZero.ne N); omega
          exact ringNext_ne_self hN2 i hself
      lastTok_seq_eq := fun i hpos => by simp at hpos
      seq_zero_known := fun _ _ _ => rfl
      progress_window := fun i a _ => by
        simp only [FTState.nodeNext, ftInitState_node, Nat.zero_mul, Nat.zero_add]
        have := i.isLt; omega
      tok_progress_le := fun p hp => by
        simp only [ftInitState_tokens, Multiset.mem_singleton] at hp
        subst hp
        exact ⟨le_rfl, fun a _ => by simp [FTState.tokProg, FTState.nodeNext]⟩
      count_diag := fun _ => rfl
      basicMsg_ok := fun m hm => by simp at hm
      pair_conservation := fun _ _ _ _ _ => by simp
      token_recovery := fun _ p x _ _ _ hp_min _ => by
        have hp0 : p = 0 := by
          have hle := hp_min 0 (by simp)
          simp only [FTState.nodeNext, ftInitState_node, Nat.zero_mul, Nat.zero_add] at hle
          ext; exact Nat.eq_zero_of_le_zero hle
        subst hp0
        exact Or.inl ⟨ftInitToken N, by simp, by simp [FTState.tokProg, FTState.nodeNext]⟩ }

/-- Helper for single-node updates that preserve `seq`, `count`, `crashed`, `basicMsgs`,
`announced`, and `knownCrashed` (covering `becomePassive` and all `failureDetector` branches). -/
private theorem ftBaseInv_of_single_node_upd [NeZero N] {s : FTState N} (hinv : FTBaseInv s)
    (i : Fin N) (nd' : FTNodeState N) (toks' : Multiset (Fin N × FTToken N))
    (hseq : nd'.seq = (s.node i).seq)
    (hcnt : nd'.count = (s.node i).count)
    (hkc : nd'.knownCrashed = (s.node i).knownCrashed)
    (hknown_sub : nd'.knownCrashed ∪ nd'.report ⊆ s.crashed)
    (hdisj : Disjoint nd'.knownCrashed nd'.report)
    (hlt_sub : nd'.lastTok.crashed ⊆ nd'.knownCrashed ∪ nd'.report)
    (htok_cr : ∀ p ∈ toks', p.2.crashed ⊆ s.crashed)
    (hself : i ∉ nd'.knownCrashed ∪ nd'.report)
    (hnxt_notMem : s.announced = none → nd'.next ∉ nd'.knownCrashed ∪ nd'.report)
    (hnxt_bet : ∀ x, RingBetween i nd'.next x → x ∈ nd'.knownCrashed ∪ nd'.report)
    (hnxt_self : nd'.next = i → ∀ x, x ≠ i → x ∈ nd'.knownCrashed ∪ nd'.report)
    (hlt_seq : 0 < nd'.seq → nd'.next ≠ i →
      nd'.lastTok.seq = nd'.seq + if nd'.next < i then 1 else 0)
    (htok_prog : ∀ p ∈ toks',
      1 ≤ p.2.seq ∧ ∀ a : Fin N, a ∉ s.crashed → FTState.tokProg p.1 p.2 ≤ s.nodeNext a)
    (hrec : s.announced = none →
      ∀ p x : Fin N, p ∉ s.crashed → x ∉ s.crashed → p ≠ x →
        (∀ a : Fin N, a ∉ s.crashed → s.nodeNext p ≤ s.nodeNext a) →
        (∀ a : Fin N, a ∉ s.crashed → s.nodeNext a ≤ s.nodeNext x) →
        (∃ tok : FTToken N, (p, tok) ∈ toks' ∧ FTState.tokProg p tok = s.nodeNext p) ∨
          (Function.update s.node i nd' x).next ≠ p) :
    FTBaseInv { s with node := Function.update s.node i nd', tokens := toks' } := by
  let s1 : FTState N := { s with node := Function.update s.node i nd', tokens := toks' }
  have hnn : ∀ u, s1.nodeNext u = s.nodeNext u := fun u => by
    by_cases hu : u = i <;> simp [FTState.nodeNext, s1, hu, hseq]
  have hkc_all : ∀ u, (s1.node u).knownCrashed = (s.node u).knownCrashed := fun u => by
    by_cases hu : u = i <;> simp [s1, hu, hkc]
  have hcnt_all : ∀ u, (s1.node u).count = (s.node u).count := fun u => by
    by_cases hu : u = i <;> simp [s1, hu, hcnt]
  change FTBaseInv s1
  exact
    { known_sub_crashed := ftNode_upd_all (P := fun _ nd => nd.knownCrashed ∪ nd.report ⊆ s.crashed)
        hknown_sub hinv.known_sub_crashed
      disjoint_known_report := ftNode_upd_all (P := fun _ nd => Disjoint nd.knownCrashed nd.report)
        hdisj hinv.disjoint_known_report
      lastTok_crashed_sub := ftNode_upd_all
        (P := fun _ nd => nd.lastTok.crashed ⊆ nd.knownCrashed ∪ nd.report)
        hlt_sub hinv.lastTok_crashed_sub
      tok_crashed_sub := htok_cr
      self_notMem_known := ftNode_upd_all (P := fun k nd => k ∉ nd.knownCrashed ∪ nd.report)
        hself hinv.self_notMem_known
      next_notMem_known := fun ha =>
        ftNode_upd_all (P := fun _ nd => nd.next ∉ nd.knownCrashed ∪ nd.report)
          (hnxt_notMem ha) (hinv.next_notMem_known ha)
      next_between_mem := ftNode_upd_all
        (P := fun k nd => ∀ x, RingBetween k nd.next x → x ∈ nd.knownCrashed ∪ nd.report)
        hnxt_bet hinv.next_between_mem
      next_eq_self_all := ftNode_upd_all
        (P := fun k nd => nd.next = k → ∀ x, x ≠ k → x ∈ nd.knownCrashed ∪ nd.report)
        hnxt_self hinv.next_eq_self_all
      lastTok_seq_eq := ftNode_upd_all
        (P := fun k nd => 0 < nd.seq → nd.next ≠ k →
          nd.lastTok.seq = nd.seq + if nd.next < k then 1 else 0)
        hlt_seq hinv.lastTok_seq_eq
      seq_zero_known := fun k hz ha => by
        by_cases hk : k = i
        · subst hk; simpa [s1, hkc] using hinv.seq_zero_known k (by simpa [s1, hseq] using hz) ha
        · simpa [s1, hk] using hinv.seq_zero_known k (by simpa [s1, hk] using hz) ha
      progress_window := fun k a ha => by simpa [hnn] using hinv.progress_window k a ha
      tok_progress_le := fun p hp => by
        obtain ⟨h1, h2⟩ := htok_prog p hp
        exact ⟨h1, fun a ha => by simpa [hnn] using h2 a ha⟩
      count_diag := fun k => by simpa [hcnt_all] using hinv.count_diag k
      basicMsg_ok := fun m hm => by simpa [hnn] using hinv.basicMsg_ok m hm
      pair_conservation := fun a b hab h1 h2 => by
        simpa [hcnt_all] using
          hinv.pair_conservation a b hab (by simpa [hkc_all] using h1) (by simpa [hkc_all] using h2)
      token_recovery := fun ha p x hp hx hpx hmin hmax => by
        simpa [s1, hnn] using hrec ha p x hp hx hpx
          (fun a ha' => by simpa [hnn] using hmin a ha')
          (fun a ha' => by simpa [hnn] using hmax a ha') }

/-- Helper for announcement steps that only update `s.node i`, shrink `s.tokens`, and set
`announced := some i` while preserving `seq`, `count`, `crashed`, `basicMsgs` and growing
`knownCrashed`. -/
private theorem ftBaseInv_of_announce_upd [NeZero N] {s : FTState N} (hinv : FTBaseInv s)
    (i : Fin N) (nd' : FTNodeState N) (toks' : Multiset (Fin N × FTToken N))
    (hseq : nd'.seq = (s.node i).seq)
    (hcnt : nd'.count = (s.node i).count)
    (hkc_grow : (s.node i).knownCrashed ⊆ nd'.knownCrashed)
    (hknown_sub : nd'.knownCrashed ∪ nd'.report ⊆ s.crashed)
    (hdisj : Disjoint nd'.knownCrashed nd'.report)
    (hlt_sub : nd'.lastTok.crashed ⊆ nd'.knownCrashed ∪ nd'.report)
    (htok_sub : ∀ p ∈ toks', p ∈ s.tokens)
    (hself : i ∉ nd'.knownCrashed ∪ nd'.report)
    (hnxt_bet : ∀ x, RingBetween i nd'.next x → x ∈ nd'.knownCrashed ∪ nd'.report)
    (hnxt_self : nd'.next = i → ∀ x, x ≠ i → x ∈ nd'.knownCrashed ∪ nd'.report)
    (hlt_seq : 0 < nd'.seq → nd'.next ≠ i →
      nd'.lastTok.seq = nd'.seq + if nd'.next < i then 1 else 0) :
    FTBaseInv { s with node := Function.update s.node i nd',
                       tokens := toks', announced := some i } := by
  let s1 : FTState N :=
    { s with node := Function.update s.node i nd', tokens := toks', announced := some i }
  have hnn : ∀ u, s1.nodeNext u = s.nodeNext u := fun u => by
    by_cases hu : u = i <;> simp [FTState.nodeNext, s1, hu, hseq]
  have hcnt_all : ∀ u, (s1.node u).count = (s.node u).count := fun u => by
    by_cases hu : u = i <;> simp [s1, hu, hcnt]
  have hkc_sub : ∀ u, (s.node u).knownCrashed ⊆ (s1.node u).knownCrashed := fun u => by
    by_cases hu : u = i
    · subst hu; simpa [s1] using hkc_grow
    · simp [s1, hu]
  change FTBaseInv s1
  exact
    { known_sub_crashed := ftNode_upd_all (P := fun _ nd => nd.knownCrashed ∪ nd.report ⊆ s.crashed)
        hknown_sub hinv.known_sub_crashed
      disjoint_known_report := ftNode_upd_all (P := fun _ nd => Disjoint nd.knownCrashed nd.report)
        hdisj hinv.disjoint_known_report
      lastTok_crashed_sub := ftNode_upd_all
        (P := fun _ nd => nd.lastTok.crashed ⊆ nd.knownCrashed ∪ nd.report)
        hlt_sub hinv.lastTok_crashed_sub
      tok_crashed_sub := fun p hp => hinv.tok_crashed_sub p (htok_sub p hp)
      self_notMem_known := ftNode_upd_all (P := fun k nd => k ∉ nd.knownCrashed ∪ nd.report)
        hself hinv.self_notMem_known
      next_notMem_known := fun ha => by simp [s1] at ha
      next_between_mem := ftNode_upd_all
        (P := fun k nd => ∀ x, RingBetween k nd.next x → x ∈ nd.knownCrashed ∪ nd.report)
        hnxt_bet hinv.next_between_mem
      next_eq_self_all := ftNode_upd_all
        (P := fun k nd => nd.next = k → ∀ x, x ≠ k → x ∈ nd.knownCrashed ∪ nd.report)
        hnxt_self hinv.next_eq_self_all
      lastTok_seq_eq := ftNode_upd_all
        (P := fun k nd => 0 < nd.seq → nd.next ≠ k →
          nd.lastTok.seq = nd.seq + if nd.next < k then 1 else 0)
        hlt_seq hinv.lastTok_seq_eq
      seq_zero_known := fun _ _ ha => by simp [s1] at ha
      progress_window := fun k a ha => by simpa [hnn] using hinv.progress_window k a ha
      tok_progress_le := fun p hp =>
        ⟨(hinv.tok_progress_le p (htok_sub p hp)).1, fun a ha => by
          simpa [hnn] using (hinv.tok_progress_le p (htok_sub p hp)).2 a ha⟩
      count_diag := fun k => by simpa [hcnt_all] using hinv.count_diag k
      basicMsg_ok := fun m hm => by simpa [hnn] using hinv.basicMsg_ok m hm
      pair_conservation := fun a b hab h1 h2 => by
        simpa [hcnt_all] using hinv.pair_conservation a b hab
          (fun h => h1 (hkc_sub a h)) (fun h => h2 (hkc_sub b h))
      token_recovery := fun ha => by simp [s1] at ha }

private theorem ftBaseInv_step_sendBasic [NeZero N] {s : FTState N} (hinv : FTBaseInv s)
    {src dst : Fin N} (hne : src ≠ dst) :
    FTBaseInv (s.sendBasicState src dst) := by
  have hseq : ∀ k, ((s.sendBasicState src dst).node k).seq = (s.node k).seq := fun k => by
    by_cases hk : k = src <;> simp [hk]
  have hkc : ∀ k, ((s.sendBasicState src dst).node k).knownCrashed = (s.node k).knownCrashed :=
    fun k => by by_cases hk : k = src <;> simp [hk]
  have hrp : ∀ k, ((s.sendBasicState src dst).node k).report = (s.node k).report := fun k => by
    by_cases hk : k = src <;> simp [hk]
  have hnx : ∀ k, ((s.sendBasicState src dst).node k).next = (s.node k).next := fun k => by
    by_cases hk : k = src <;> simp [hk]
  have hlt : ∀ k, ((s.sendBasicState src dst).node k).lastTok = (s.node k).lastTok := fun k => by
    by_cases hk : k = src <;> simp [hk]
  have hnn : ∀ k, (s.sendBasicState src dst).nodeNext k = s.nodeNext k := fun k => by
    unfold FTState.nodeNext; rw [hseq k]
  refine
    { known_sub_crashed := fun k => by rw [hkc, hrp]; exact hinv.known_sub_crashed k
      disjoint_known_report := fun k => by rw [hkc, hrp]; exact hinv.disjoint_known_report k
      lastTok_crashed_sub := fun k => by rw [hlt, hkc, hrp]; exact hinv.lastTok_crashed_sub k
      tok_crashed_sub := hinv.tok_crashed_sub
      self_notMem_known := fun k => by rw [hkc, hrp]; exact hinv.self_notMem_known k
      next_notMem_known := fun ha k => by rw [hnx, hkc, hrp]; exact hinv.next_notMem_known ha k
      next_between_mem := fun k x hx => by
        rw [hnx] at hx; rw [hkc, hrp]; exact hinv.next_between_mem k x hx
      next_eq_self_all := fun k hs x hx => by
        rw [hnx] at hs; rw [hkc, hrp]; exact hinv.next_eq_self_all k hs x hx
      lastTok_seq_eq := fun k hp hn => by
        rw [hseq] at hp; rw [hnx] at hn; rw [hlt, hseq, hnx]; exact hinv.lastTok_seq_eq k hp hn
      seq_zero_known := fun k hz ha => by
        rw [hseq] at hz; rw [hkc]; exact hinv.seq_zero_known k hz ha
      progress_window := fun k a ha => by rw [hnn, hnn]; exact hinv.progress_window k a ha
      tok_progress_le := fun p hp =>
        ⟨(hinv.tok_progress_le p hp).1, fun a ha => by
          rw [hnn]; exact (hinv.tok_progress_le p hp).2 a ha⟩
      count_diag := fun k => by
        by_cases hk : k = src
        · subst hk; simp [hne, hinv.count_diag k]
        · simp [hk, hinv.count_diag k]
      basicMsg_ok := fun m hm => by
        simp only [FTState.sendBasicState_basicMsgs, Multiset.mem_cons] at hm
        rw [hnn]
        rcases hm with rfl | hm'
        · exact ⟨hne, le_rfl⟩
        · exact hinv.basicMsg_ok m hm'
      pair_conservation := fun i j hij h1 h2 => ?_
      token_recovery := fun hann p x hp hx hpx hmin hmax => by
        rw [hnx, hnn]
        exact hinv.token_recovery hann p x hp hx hpx
          (fun a ha => by simpa [hnn] using hmin a ha)
          (fun a ha => by simpa [hnn] using hmax a ha) }
  have hpc := hinv.pair_conservation i j hij (hkc i ▸ h1) (hkc j ▸ h2)
  have hcnt_upd : ∀ a b, ((s.sendBasicState src dst).node a).count b =
      (s.node a).count b + if a = src ∧ b = dst then 1 else 0 := fun a b => by
    by_cases ha : a = src
    · subst ha; by_cases hb : b = dst <;> simp [hb]
    · simp [ha]
  rw [hcnt_upd i j, hcnt_upd j i]
  simp only [FTState.sendBasicState_basicMsgs, Multiset.filter_cons]
  by_cases hmatch : (src = i ∧ dst = j) ∨ (src = j ∧ dst = i)
  · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hne' : ¬ (dst = src ∧ src = dst) := fun h => hne h.2
      simp only [and_self, true_or, ↓reduceIte, hne', Multiset.card_add, Multiset.card_singleton]
      omega
    · have hne' : ¬ (dst = src ∧ src = dst) := fun h => hne h.2
      simp only [and_self, or_true, ↓reduceIte, hne', Multiset.card_add, Multiset.card_singleton]
      omega
  · have h1' : ¬ (i = src ∧ j = dst) := fun ⟨h1, h2⟩ => hmatch (Or.inl ⟨h1.symm, h2.symm⟩)
    have h2' : ¬ (j = src ∧ i = dst) := fun ⟨h1, h2⟩ => hmatch (Or.inr ⟨h1.symm, h2.symm⟩)
    simp only [hmatch, h1', h2', ↓reduceIte, zero_add]; omega

/-- Helper for transitions that leave `node` and `announced` unchanged and only update
`crashed`, `basicMsgs`, or `tokens`. -/
private theorem ftBaseInv_of_same_node [NeZero N] {s : FTState N} (hinv : FTBaseInv s)
    (cr' : Finset (Fin N)) (msgs' : Multiset (BasicMsg N)) (toks' : Multiset (Fin N × FTToken N))
    (hcr_sub : s.crashed ⊆ cr')
    (htok_cr : ∀ p ∈ toks', p.2.crashed ⊆ cr')
    (htok_prog : ∀ p ∈ toks',
      1 ≤ p.2.seq ∧ ∀ a : Fin N, a ∉ cr' → FTState.tokProg p.1 p.2 ≤ s.nodeNext a)
    (hmsg : ∀ m ∈ msgs', m.src ≠ m.dst ∧ m.sendProgress ≤ s.nodeNext m.src)
    (hpair : ∀ i j : Fin N, i ≠ j → j ∉ (s.node i).knownCrashed → i ∉ (s.node j).knownCrashed →
      (s.node i).count j + (s.node j).count i =
        ((msgs'.filter fun m => (m.src = i ∧ m.dst = j) ∨ (m.src = j ∧ m.dst = i)).card : ℤ))
    (hrec : s.announced = none →
      ∀ p x : Fin N, p ∉ cr' → x ∉ cr' → p ≠ x →
        (∀ a : Fin N, a ∉ cr' → s.nodeNext p ≤ s.nodeNext a) →
        (∀ a : Fin N, a ∉ cr' → s.nodeNext a ≤ s.nodeNext x) →
        (∃ tok : FTToken N, (p, tok) ∈ toks' ∧ FTState.tokProg p tok = s.nodeNext p) ∨
          (s.node x).next ≠ p) :
    FTBaseInv { s with crashed := cr', basicMsgs := msgs', tokens := toks' } :=
  { known_sub_crashed := fun k => (hinv.known_sub_crashed k).trans hcr_sub
    disjoint_known_report := hinv.disjoint_known_report
    lastTok_crashed_sub := hinv.lastTok_crashed_sub
    tok_crashed_sub := htok_cr
    self_notMem_known := hinv.self_notMem_known
    next_notMem_known := hinv.next_notMem_known
    next_between_mem := hinv.next_between_mem
    next_eq_self_all := hinv.next_eq_self_all
    lastTok_seq_eq := hinv.lastTok_seq_eq
    seq_zero_known := hinv.seq_zero_known
    progress_window := fun k a ha => hinv.progress_window k a (fun h => ha (hcr_sub h))
    tok_progress_le := htok_prog
    count_diag := hinv.count_diag
    basicMsg_ok := hmsg
    pair_conservation := hpair
    token_recovery := hrec }

private theorem ftBaseInv_step_recvBasic [NeZero N] {s : FTState N} (hinv : FTBaseInv s)
    {src dst : Fin N} {mSeq : ℕ} (hmem : ⟨src, dst, mSeq⟩ ∈ s.basicMsgs) :
    FTBaseInv (s.recvBasicState src dst mSeq) := by
  have hsrc_ne_dst : src ≠ dst := (hinv.basicMsg_ok ⟨src, dst, mSeq⟩ hmem).1
  have hfe : ∀ i j : Fin N,
      (s.basicMsgs.filter fun m =>
        (m.src = i ∧ m.dst = j) ∨ (m.src = j ∧ m.dst = i)).card =
      ((s.basicMsgs.erase ⟨src, dst, mSeq⟩).filter fun m =>
        (m.src = i ∧ m.dst = j) ∨ (m.src = j ∧ m.dst = i)).card +
      if (src = i ∧ dst = j) ∨ (src = j ∧ dst = i) then 1 else 0 := fun i j => by
    conv_lhs => rw [← Multiset.cons_erase hmem, Multiset.filter_cons]
    split_ifs <;> simp
  by_cases hign : src ∈ (s.node dst).knownCrashed
  · rw [FTState.recvBasicState_of_known s src dst mSeq hign]
    refine ftBaseInv_of_same_node hinv s.crashed (s.basicMsgs.erase ⟨src, dst, mSeq⟩) s.tokens
      Finset.Subset.rfl hinv.tok_crashed_sub hinv.tok_progress_le
      (fun m hm => hinv.basicMsg_ok m (Multiset.mem_of_mem_erase hm)) ?_ hinv.token_recovery
    intro i j hij h1 h2
    have hnotmatch : ¬ ((src = i ∧ dst = j) ∨ (src = j ∧ dst = i)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h2 hign
      · exact h1 hign
    have hfe' := hfe i j
    simp only [hnotmatch, ↓reduceIte, add_zero] at hfe'
    rw [← hfe']
    exact hinv.pair_conservation i j hij h1 h2
  · rw [FTState.recvBasicState_of_not_known s src dst mSeq hign]
    let nd' : FTNodeState N :=
      { s.node dst with
        active := true
        count := Function.update (s.node dst).count src ((s.node dst).count src - 1)
        black := if SafraState.isOffending dst src (s.node dst).seq mSeq then
          furthest dst (s.node dst).black src else (s.node dst).black }
    let s1 : FTState N :=
      { s with node := Function.update s.node dst nd',
               basicMsgs := s.basicMsgs.erase ⟨src, dst, mSeq⟩ }
    have hseq : ∀ k, (s1.node k).seq = (s.node k).seq := fun k => by
      by_cases hk : k = dst <;> simp [s1, nd', hk]
    have hkc : ∀ k, (s1.node k).knownCrashed = (s.node k).knownCrashed := fun k => by
      by_cases hk : k = dst <;> simp [s1, nd', hk]
    have hrp : ∀ k, (s1.node k).report = (s.node k).report := fun k => by
      by_cases hk : k = dst <;> simp [s1, nd', hk]
    have hnx : ∀ k, (s1.node k).next = (s.node k).next := fun k => by
      by_cases hk : k = dst <;> simp [s1, nd', hk]
    have hlt : ∀ k, (s1.node k).lastTok = (s.node k).lastTok := fun k => by
      by_cases hk : k = dst <;> simp [s1, nd', hk]
    have hnn : ∀ k, s1.nodeNext k = s.nodeNext k := fun k => by
      simp [FTState.nodeNext, hseq k]
    change FTBaseInv s1
    refine
      { known_sub_crashed := fun k => by rw [hkc, hrp]; exact hinv.known_sub_crashed k
        disjoint_known_report := fun k => by rw [hkc, hrp]; exact hinv.disjoint_known_report k
        lastTok_crashed_sub := fun k => by rw [hlt, hkc, hrp]; exact hinv.lastTok_crashed_sub k
        tok_crashed_sub := hinv.tok_crashed_sub
        self_notMem_known := fun k => by rw [hkc, hrp]; exact hinv.self_notMem_known k
        next_notMem_known := fun ha k => by rw [hnx, hkc, hrp]; exact hinv.next_notMem_known ha k
        next_between_mem := fun k x hx => by
          rw [hnx] at hx; rw [hkc, hrp]; exact hinv.next_between_mem k x hx
        next_eq_self_all := fun k hs x hx => by
          rw [hnx] at hs; rw [hkc, hrp]; exact hinv.next_eq_self_all k hs x hx
        lastTok_seq_eq := fun k hp hn => by
          rw [hseq] at hp; rw [hnx] at hn; rw [hlt, hseq, hnx]; exact hinv.lastTok_seq_eq k hp hn
        seq_zero_known := fun k hz ha => by
          rw [hseq] at hz; rw [hkc]; exact hinv.seq_zero_known k hz ha
        progress_window := fun k a ha => by rw [hnn, hnn]; exact hinv.progress_window k a ha
        tok_progress_le := fun p hp =>
          ⟨(hinv.tok_progress_le p hp).1, fun a ha => by
            rw [hnn]; exact (hinv.tok_progress_le p hp).2 a ha⟩
        count_diag := fun k => by
          by_cases hk : k = dst
          · subst hk; simp [s1, nd', hsrc_ne_dst.symm, hinv.count_diag k]
          · simp [s1, hk, hinv.count_diag k]
        basicMsg_ok := fun m hm => by
          rw [hnn]; exact hinv.basicMsg_ok m (Multiset.mem_of_mem_erase hm)
        pair_conservation := fun i j hij h1 h2 => ?_
        token_recovery := fun ha p x hp hx hpx hmin hmax => by
          rw [hnx, hnn]
          exact hinv.token_recovery ha p x hp hx hpx
            (fun a ha' => by simpa [hnn] using hmin a ha')
            (fun a ha' => by simpa [hnn] using hmax a ha') }
    have hpc := hinv.pair_conservation i j hij
      (by simpa [hkc] using h1) (by simpa [hkc] using h2)
    have hcnt_upd : ∀ a b, (s1.node a).count b =
        (s.node a).count b - if a = dst ∧ b = src then 1 else 0 := fun a b => by
      by_cases ha : a = dst
      · subst ha; by_cases hb : b = src <;> simp [s1, nd', hb]
      · simp [s1, ha]
    rw [hcnt_upd i j, hcnt_upd j i]
    have hfe' := hfe i j
    by_cases hmatch : (src = i ∧ dst = j) ∨ (src = j ∧ dst = i)
    · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hne' : ¬ (src = dst ∧ dst = src) := fun h => hsrc_ne_dst h.1
        simp only [s1, and_self, true_or, ↓reduceIte, hne'] at hfe' ⊢; omega
      · have hne' : ¬ (src = dst ∧ dst = src) := fun h => hsrc_ne_dst h.1
        simp only [s1, and_self, or_true, ↓reduceIte, hne'] at hfe' ⊢; omega
    · have h1'' : ¬ (i = dst ∧ j = src) := fun ⟨h1, h2⟩ => hmatch (Or.inr ⟨h2.symm, h1.symm⟩)
      have h2'' : ¬ (j = dst ∧ i = src) := fun ⟨h1, h2⟩ => hmatch (Or.inl ⟨h2.symm, h1.symm⟩)
      simp only [s1, hmatch, h1'', h2'', ↓reduceIte] at hfe' ⊢; omega

private theorem ftBaseInv_step_crash [NeZero N] {s : FTState N} (hinv : FTBaseInv s)
    {c : Fin N} (hc_alive : c ∉ s.crashed) :
    FTBaseInv (s.crashState c) := by
  have hsub : s.crashed ⊆ insert c s.crashed := Finset.subset_insert c s.crashed
  refine ftBaseInv_of_same_node hinv (insert c s.crashed) s.basicMsgs s.tokens hsub
    (fun p hp => (hinv.tok_crashed_sub p hp).trans hsub)
    (fun p hp => ⟨(hinv.tok_progress_le p hp).1, fun a ha =>
      (hinv.tok_progress_le p hp).2 a (fun h => ha (hsub h))⟩)
    hinv.basicMsg_ok hinv.pair_conservation (fun hann p x hp hx hpx hmin hmax => ?_)
  have hp_old : p ∉ s.crashed := fun h => hp (hsub h)
  have hx_old : x ∉ s.crashed := fun h => hx (hsub h)
  have hpc : p ≠ c := fun h => hp (h ▸ Finset.mem_insert_self c s.crashed)
  have hxc : x ≠ c := fun h => hx (h ▸ Finset.mem_insert_self c s.crashed)
  have hmin_old : ∀ a, a ∉ s.crashed → a ≠ c → s.nodeNext p ≤ s.nodeNext a := fun a ha hac =>
    hmin a (by simp [ha, hac])
  have hmax_old : ∀ a, a ∉ s.crashed → a ≠ c → s.nodeNext a ≤ s.nodeNext x := fun a ha hac =>
    hmax a (by simp [ha, hac])
  by_cases hcp : s.nodeNext c < s.nodeNext p
  · have hc_min : ∀ a, a ∉ s.crashed → s.nodeNext c ≤ s.nodeNext a := fun a ha => by
      by_cases hac : a = c
      · subst hac; exact le_rfl
      · exact le_trans (le_of_lt hcp) (hmin_old a ha hac)
    refine Or.inr fun heq => ?_
    have hbet : RingBetween x p c := by
      have hlt_x := hinv.progress_window x c hc_alive
      have hlt_p := hinv.progress_window p c hc_alive
      have hpx_lt : s.nodeNext p < s.nodeNext x :=
        lt_of_le_of_ne (hmax_old p hp_old hpc) fun h => hpx (ftNodeNext_injective_mod h)
      have hcx := ftNodeNext_eq_add_ringDist (hc_min x hx_old) hlt_x
      have hcp' := ftNodeNext_eq_add_ringDist (hc_min p hp_old) hlt_p
      have hd_cx := ringDist_add_symm hxc.symm
      have hd_cp : ringDist c p < ringDist c x := by omega
      have hd_xp := ringDist_add_of_gt (i := c) (j := x) (k := p) hd_cp
      have hxc_pos : 0 < ringDist x c := (ringDist_pos_iff x c).mpr hxc.symm
      have hcp_pos : 0 < ringDist c p := (ringDist_pos_iff c p).mpr hpc
      exact ⟨hxc_pos, by omega⟩
    exact hc_alive (hinv.known_sub_crashed x (hinv.next_between_mem x c (heq ▸ hbet)))
  · by_cases hcx : s.nodeNext x < s.nodeNext c
    · refine Or.inr fun heq => ?_
      have hbet : RingBetween x p c := by
        have hp_min : ∀ a, a ∉ s.crashed → s.nodeNext p ≤ s.nodeNext a := fun a ha => by
          by_cases hac : a = c
          · subst hac; omega
          · exact hmin_old a ha hac
        have hpx_lt : s.nodeNext p < s.nodeNext x :=
          lt_of_le_of_ne (hmax_old p hp_old hpc) fun h => hpx (ftNodeNext_injective_mod h)
        have hpx_eq := ftNodeNext_eq_add_ringDist (le_of_lt hpx_lt)
          (hinv.progress_window x p hp_old)
        have hpc_eq := ftNodeNext_eq_add_ringDist (hp_min c hc_alive)
          (hinv.progress_window c p hp_old)
        have hd_xc : ringDist p x + ringDist x c = ringDist p c := ringDist_add_of_le (by omega)
        have hd_xp := ringDist_add_symm hpx
        have hxc_pos : 0 < ringDist x c := (ringDist_pos_iff x c).mpr hxc.symm
        have hpc_lt := ringDist_lt p c
        exact ⟨hxc_pos, by omega⟩
      exact hc_alive (hinv.known_sub_crashed x (hinv.next_between_mem x c (heq ▸ hbet)))
    · exact hinv.token_recovery hann p x hp_old hx_old hpx
        (fun a ha => by by_cases hac : a = c <;> [subst hac; exact hmin_old a ha hac]; omega)
        (fun a ha => by by_cases hac : a = c <;> [subst hac; exact hmax_old a ha hac]; omega)

private theorem ftBaseInv_step_fd [NeZero N] {s : FTState N} (hinv : FTBaseInv s)
    {i j : Fin N} (hi_alive : i ∉ s.crashed) (hj_cr : j ∈ s.crashed)
    (hj_new : j ∉ (s.node i).knownCrashed ∪ (s.node i).report) :
    FTBaseInv (s.failureDetectorState i j) := by
  let nd := s.node i
  let rep1 := insert j nd.report
  let nxt1 := nextAliveFrom nd.next (nd.knownCrashed ∪ rep1)
  let blk1 := if nd.black ≠ i then furthest i nd.black nxt1 else nd.black
  let newTok : FTToken N :=
    { count := nd.lastTok.count, black := i,
      seq := if nxt1 < i then nd.seq + 1 else nd.lastTok.seq,
      crashed := nd.lastTok.crashed ∪ rep1 }
  have hj_ne_i : j ≠ i := fun h => hi_alive (h ▸ hj_cr)
  have hrep_sub : nd.knownCrashed ∪ rep1 ⊆ s.crashed := by
    intro x hx
    simp only [rep1, Finset.mem_union, Finset.mem_insert] at hx
    rcases hx with hkc | rfl | hrp
    · exact hinv.known_sub_crashed i (Finset.mem_union_left _ hkc)
    · exact hj_cr
    · exact hinv.known_sub_crashed i (Finset.mem_union_right _ hrp)
  have hdisj_i : Disjoint nd.knownCrashed rep1 := by
    rw [Finset.disjoint_left]
    intro x hxk hxr
    simp only [rep1, Finset.mem_insert] at hxr
    rcases hxr with rfl | hxr'
    · exact hj_new (Finset.mem_union_left _ hxk)
    · exact Finset.disjoint_left.mp (hinv.disjoint_known_report i) hxk hxr'
  have hself_i : i ∉ nd.knownCrashed ∪ rep1 := fun h => hi_alive (hrep_sub h)
  have hlt_sub : nd.lastTok.crashed ⊆ nd.knownCrashed ∪ rep1 :=
    (hinv.lastTok_crashed_sub i).trans
      (Finset.union_subset_union_right (Finset.subset_insert j nd.report))
  by_cases hj_next : j = nd.next
  · have hspec := nextAliveFrom_spec (i := i) (start := nd.next)
      (skip := nd.knownCrashed ∪ rep1) hself_i
      (fun x hx => Finset.union_subset_union_right (Finset.subset_insert j nd.report)
        (hinv.next_between_mem i x hx))
      (Or.inr (Finset.mem_union_right _ (by simp [rep1, hj_next])))
    obtain ⟨hnxt_notMem, hnxt_bet, hnxt_self, hnxt_gt⟩ := hspec
    by_cases hnxt_eq_i : nxt1 = i
    · rw [FTState.failureDetectorState_of_sole s i j hj_next hnxt_eq_i]
      exact ftBaseInv_of_single_node_upd hinv i { nd with next := i, report := rep1 } s.tokens
        rfl rfl rfl hrep_sub hdisj_i hlt_sub hinv.tok_crashed_sub hself_i (fun _ => hself_i)
        (fun _ hx => absurd hx.2 (by simp))
        (fun _ x hx => hnxt_self hnxt_eq_i x hx)
        (fun _ hn => absurd rfl hn)
        hinv.tok_progress_le
        (fun _ p x hp hx hpx _ _ => by
          exfalso
          by_cases hpi : p = i
          · subst hpi; exact hx (hrep_sub (hnxt_self hnxt_eq_i x hpx.symm))
          · exact hp (hrep_sub (hnxt_self hnxt_eq_i p hpi)))
    · have hdist_lt : ringDist i nd.next < ringDist i nxt1 := hnxt_gt hnxt_eq_i
      have hnot_old_lt : ¬ nxt1 < i → ¬ nd.next < i := by
        intro hge hlt
        have hge' : i.val ≤ nxt1.val := by rw [Fin.lt_def] at hge; omega
        have hlt' : nd.next.val < i.val := by rw [Fin.lt_def] at hlt; exact hlt
        rw [ringDist_of_le hge', ringDist_of_gt hlt'] at hdist_lt
        have := nxt1.isLt; omega
      have hnd_next_ne_i : nd.next ≠ i := fun h => hj_ne_i (hj_next.trans h)
      by_cases hsend_cond : nd.seq > 0 ∨ nxt1 < i
      · rw [FTState.failureDetectorState_of_resend s i j hj_next hnxt_eq_i hsend_cond]
        have hnewTok_crashed : newTok.crashed ⊆ nd.knownCrashed ∪ rep1 :=
          Finset.union_subset hlt_sub Finset.subset_union_right
        have hnewTok_seq_pos : 1 ≤ newTok.seq := by
          unfold newTok; dsimp only
          by_cases hlt' : nxt1 < i
          · simp only [hlt', ↓reduceIte]; omega
          · simp only [hlt', ↓reduceIte]
            have hseq_pos : 0 < (s.node i).seq := hsend_cond.resolve_right hlt'
            have hlt_eq := hinv.lastTok_seq_eq i hseq_pos hnd_next_ne_i
            dsimp only [nd] at hlt_eq ⊢; omega
        have hnewTok_seq_eq : 0 < nd.seq →
            newTok.seq = nd.seq + if nxt1 < i then 1 else 0 := fun hseq_pos => by
          unfold newTok; dsimp only
          by_cases hlt' : nxt1 < i
          · simp [hlt']
          · simp only [hlt', ↓reduceIte, add_zero]
            have hlt_eq := hinv.lastTok_seq_eq i hseq_pos hnd_next_ne_i
            have hnot_old := hnot_old_lt hlt'
            dsimp only [nd] at hlt_eq hnot_old ⊢
            rw [hlt_eq]; simp [hnot_old]
        have hnewTok_prog_pos : 0 < nd.seq →
            FTState.tokProg nxt1 newTok + N = s.nodeNext i + ringDist i nxt1 := fun hseq_pos => by
          unfold FTState.tokProg FTState.nodeNext
          rw [hnewTok_seq_eq hseq_pos]
          have h1 := progress_add_ringDist i nxt1 (nd.seq - 1)
          have hsub : (nd.seq - 1) * N + N = nd.seq * N := by
            have hadd1 : nd.seq - 1 + 1 = nd.seq := by omega
            conv_rhs => rw [← hadd1, Nat.add_mul, Nat.one_mul]
          by_cases hlt' : nxt1 < i
          · simp only [hlt', ↓reduceIte] at h1 ⊢
            rw [Nat.add_sub_cancel]
            have hadd1 : nd.seq - 1 + 1 = nd.seq := by omega
            rw [hadd1] at h1
            dsimp only [nd] at h1 hsub ⊢; omega
          · simp only [hlt', ↓reduceIte, add_zero] at h1 ⊢
            dsimp only [nd] at h1 hsub ⊢; omega
        have hnewTok_prog_le : ∀ a : Fin N, a ∉ s.crashed →
            FTState.tokProg nxt1 newTok ≤ s.nodeNext a := by
          intro a ha
          rcases Nat.eq_zero_or_pos nd.seq with hseq0 | hseq_pos
          · have hlt' : nxt1 < i := hsend_cond.resolve_left (by omega)
            have hprog : FTState.tokProg nxt1 newTok = nxt1.val := by
              simp [FTState.tokProg, newTok, hlt', hseq0]
            rw [hprog]
            have hlt_all := (mem_of_lt_of_ringBetween hnxt_bet hlt').2
            have ha_ge : nxt1.val ≤ a.val := by
              by_contra hlt_a
              exact ha (hrep_sub (hlt_all a (by rw [Fin.lt_def]; omega)))
            unfold FTState.nodeNext; omega
          · have hprog := hnewTok_prog_pos hseq_pos
            by_cases hai : a = i
            · subst hai; have := ringDist_lt a nxt1; omega
            · have hwin := hinv.progress_window i a ha
              by_contra hgt
              have hlt1 : s.nodeNext i < s.nodeNext a + N := hwin
              have hlt2 : s.nodeNext a + N < s.nodeNext i + ringDist i nxt1 := by omega
              have hadd : s.nodeNext a + N = s.nodeNext i + ringDist i a := by
                unfold FTState.nodeNext at hlt1 hlt2 ⊢
                have hltN_a := a.isLt; have hltN_i := i.isLt; have hd_lt := ringDist_lt i nxt1
                by_cases hia : i.val ≤ a.val
                · rw [ringDist_of_le hia]
                  have hseq_eq : (s.node a).seq + 1 = (s.node i).seq := by
                    by_contra hne
                    rcases Nat.lt_or_gt_of_ne hne with h1 | h2
                    · have := Nat.mul_le_mul_right N
                        (show (s.node a).seq + 2 ≤ (s.node i).seq from h1)
                      rw [Nat.add_mul] at this; omega
                    · have := Nat.mul_le_mul_right N
                        (show (s.node i).seq ≤ (s.node a).seq by omega)
                      omega
                  have := congrArg (· * N) hseq_eq
                  rw [Nat.add_mul, Nat.one_mul] at this; omega
                · rw [ringDist_of_gt (Nat.lt_of_not_le hia)]
                  have hseq_eq : (s.node a).seq = (s.node i).seq := by
                    by_contra hne
                    rcases Nat.lt_or_gt_of_ne hne with h1 | h2
                    · have := Nat.mul_le_mul_right N
                        (show (s.node a).seq + 1 ≤ (s.node i).seq from h1)
                      rw [Nat.add_mul, Nat.one_mul] at this; omega
                    · have := Nat.mul_le_mul_right N
                        (show (s.node i).seq + 1 ≤ (s.node a).seq from h2)
                      rw [Nat.add_mul, Nat.one_mul] at this; omega
                  rw [hseq_eq]; omega
              have hbet_a : RingBetween i nxt1 a := ⟨(ringDist_pos_iff i a).mpr hai, by omega⟩
              exact ha (hrep_sub (hnxt_bet a hbet_a))
        exact ftBaseInv_of_single_node_upd hinv i
          { nd with black := blk1, next := nxt1, report := rep1, lastTok := newTok }
          ((nxt1, newTok) ::ₘ s.tokens) rfl rfl rfl hrep_sub hdisj_i hnewTok_crashed
          (fun p hp => by
            simp only [Multiset.mem_cons] at hp
            rcases hp with rfl | hp'
            · exact hnewTok_crashed.trans hrep_sub
            · exact hinv.tok_crashed_sub p hp')
          hself_i (fun _ => hnxt_notMem) hnxt_bet (fun hs => absurd hs hnxt_eq_i)
          (fun hp _ => hnewTok_seq_eq hp)
          (fun p hp => by
            simp only [Multiset.mem_cons] at hp
            rcases hp with rfl | hp'
            · exact ⟨hnewTok_seq_pos, hnewTok_prog_le⟩
            · exact hinv.tok_progress_le p hp')
          (fun hann p x hp hx hpx hmin hmax => by
            rcases hinv.token_recovery hann p x hp hx hpx hmin hmax with ⟨tok', hm', hp'⟩ | hne_x
            · exact Or.inl ⟨tok', Multiset.mem_cons_of_mem hm', hp'⟩
            · by_cases hxi : x = i
              · subst hxi
                by_cases hnp : nxt1 = p
                · subst hnp
                  refine Or.inl ⟨newTok, Multiset.mem_cons_self _ _,
                    le_antisymm (hnewTok_prog_le nxt1 hp) ?_⟩
                  rcases Nat.eq_zero_or_pos nd.seq with hseq0 | hseq_pos
                  · have hpx_lt : s.nodeNext nxt1 < s.nodeNext x :=
                      lt_of_le_of_ne (hmax nxt1 hp) fun h => hpx (ftNodeNext_injective_mod h)
                    have hseq_p0 : (s.node nxt1).seq = 0 := by
                      unfold FTState.nodeNext at hpx_lt
                      rw [hseq0, Nat.zero_mul, Nat.zero_add] at hpx_lt
                      have hxlt := x.isLt
                      by_contra hnz
                      have := Nat.mul_le_mul_right N (Nat.pos_of_ne_zero hnz)
                      omega
                    have hlt' : nxt1 < x := hsend_cond.resolve_left (by omega)
                    simp [FTState.tokProg, newTok, hlt', hseq0, FTState.nodeNext, hseq_p0]
                  · have hprog := hnewTok_prog_pos hseq_pos
                    have hpx_eq := ftNodeNext_eq_add_ringDist (hmax nxt1 hp)
                      (hinv.progress_window x nxt1 hp)
                    have hsymm := ringDist_add_symm hpx
                    omega
                · exact Or.inr (by simpa using hnp)
              · exact Or.inr (by simpa [hxi] using hne_x))
      · rw [FTState.failureDetectorState_of_no_resend s i j hj_next hnxt_eq_i hsend_cond]
        have hseq0 : nd.seq = 0 := by omega
        have hge_i : ¬ nxt1 < i := fun h => hsend_cond (Or.inr h)
        exact ftBaseInv_of_single_node_upd hinv i
          { nd with black := blk1, next := nxt1, report := rep1 } s.tokens
          rfl rfl rfl hrep_sub hdisj_i hlt_sub hinv.tok_crashed_sub hself_i (fun _ => hnxt_notMem)
          hnxt_bet (fun hs => absurd hs hnxt_eq_i) (fun hp => by dsimp only at hp; omega)
          hinv.tok_progress_le
          (fun hann p x hp hx hpx hmin hmax => by
            rcases hinv.token_recovery hann p x hp hx hpx hmin hmax with ⟨tok', hm', hp'⟩ | hne_x
            · exact Or.inl ⟨tok', hm', hp'⟩
            · by_cases hxi : x = i
              · subst hxi
                refine Or.inr fun heq => ?_
                simp only [Function.update_self] at heq
                have hpx_lt : s.nodeNext p < s.nodeNext x :=
                  lt_of_le_of_ne (hmax p hp) fun h => hpx (ftNodeNext_injective_mod h)
                have hp_lt_x : p < x := by
                  unfold FTState.nodeNext at hpx_lt
                  rw [hseq0, Nat.zero_mul, Nat.zero_add] at hpx_lt
                  have hpseq : (s.node p).seq = 0 := by
                    have hxlt := x.isLt
                    by_contra hnz
                    have := Nat.mul_le_mul_right N (Nat.pos_of_ne_zero hnz)
                    omega
                  rw [hpseq, Nat.zero_mul, Nat.zero_add] at hpx_lt
                  exact hpx_lt
                exact hge_i (heq ▸ hp_lt_x)
              · exact Or.inr (by simpa [hxi] using hne_x))
  · rw [FTState.failureDetectorState_of_ne_next s i j hj_next]
    exact ftBaseInv_of_single_node_upd hinv i { nd with report := rep1 } s.tokens
      rfl rfl rfl hrep_sub hdisj_i hlt_sub hinv.tok_crashed_sub hself_i
      (fun ha => by
        simp only [rep1, Finset.mem_union, Finset.mem_insert]
        rintro (hkc | hjeq | hrp)
        · exact hinv.next_notMem_known ha i (Finset.mem_union_left _ hkc)
        · exact hj_next hjeq.symm
        · exact hinv.next_notMem_known ha i (Finset.mem_union_right _ hrp))
      (fun x hx => Finset.union_subset_union_right (Finset.subset_insert j nd.report)
        (hinv.next_between_mem i x hx))
      (fun hs x hx => Finset.union_subset_union_right (Finset.subset_insert j nd.report)
        (hinv.next_eq_self_all i hs x hx))
      (hinv.lastTok_seq_eq i) hinv.tok_progress_le
      (fun hann p x hp hx hpx hmin hmax => by
        have hnx : ∀ u, (Function.update s.node i { nd with report := rep1 } u).next =
            (s.node u).next := fun u => by by_cases hu : u = i <;> simp [hu, nd]
        simpa [hnx] using hinv.token_recovery hann p x hp hx hpx hmin hmax)

private theorem ftBaseInv_step_recvToken [NeZero N] {s : FTState N} (hinv : FTBaseInv s)
    {i : Fin N} {tok : FTToken N} (hi_alive : i ∉ s.crashed) (hmem_tok : (i, tok) ∈ s.tokens)
    (hseq_eq : tok.seq = (s.node i).seq + 1) (hann_none : s.announced = none) :
    FTBaseInv (s.recvTokenState i tok) := by
  have htok_cr : tok.crashed ⊆ s.crashed := hinv.tok_crashed_sub (i, tok) hmem_tok
  have htok_prog_i : FTState.tokProg i tok = s.nodeNext i :=
    (ftTokProg_eq_nodeNext_iff (hinv.tok_progress_le (i, tok) hmem_tok).1).mpr hseq_eq
  have hi_min : ∀ a : Fin N, a ∉ s.crashed → s.nodeNext i ≤ s.nodeNext a := fun a ha =>
    htok_prog_i ▸ (hinv.tok_progress_le (i, tok) hmem_tok).2 a ha
  let nd := s.node i
  let blk1 := furthest i nd.black tok.black
  let ct1 := tok.crashed \ nd.knownCrashed
  let ci1 := nd.knownCrashed ∪ ct1
  let rep1 := nd.report \ ct1
  let tokCount1 :=
    if blk1 = i ∨ rep1 = ∅ then
      Function.update tok.count i (∑ j ∈ Finset.univ \ ci1, nd.count j)
    else tok.count
  let sumI := ∑ j ∈ Finset.univ \ ci1, tokCount1 j
  let needNS := decide (nd.next ∈ ct1)
  let nxt1 := if needNS then nextAliveFrom nd.next (ci1 ∪ rep1) else nd.next
  let blk2 := if needNS ∧ blk1 ≠ i then furthest i blk1 nxt1 else blk1
  let seqT1 := if nxt1 < i then tok.seq + 1 else tok.seq
  let newTok : FTToken N :=
    if rep1 ≠ ∅ then
      { count := tokCount1, black := i, seq := seqT1, crashed := ct1 ∪ rep1 }
    else
      { count := tokCount1, black := furthest i blk2 nxt1, seq := seqT1, crashed := ct1 }
  let ci2 := if rep1 ≠ ∅ then ci1 ∪ rep1 else ci1
  let rep2 := if rep1 ≠ ∅ then ∅ else rep1
  have hci1_sub : ci1 ∪ rep1 ⊆ s.crashed := by
    intro x hx
    simp only [ci1, ct1, rep1, Finset.mem_union, Finset.mem_sdiff] at hx
    rcases hx with (hkc | ⟨htc, _⟩) | ⟨hrp, _⟩
    · exact hinv.known_sub_crashed i (Finset.mem_union_left _ hkc)
    · exact htok_cr htc
    · exact hinv.known_sub_crashed i (Finset.mem_union_right _ hrp)
  have hdisj1 : Disjoint ci1 rep1 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [ci1, ct1, rep1, Finset.mem_union, Finset.mem_sdiff] at hx1 hx2
    rcases hx1 with hkc | ⟨htc, _⟩
    · exact Finset.disjoint_left.mp (hinv.disjoint_known_report i) hkc hx2.1
    · exact hx2.2 ⟨htc, fun h => Finset.disjoint_left.mp (hinv.disjoint_known_report i) h hx2.1⟩
  have hself1 : i ∉ ci1 ∪ rep1 := fun h => hi_alive (hci1_sub h)
  have hsub_old_union : nd.knownCrashed ∪ nd.report ⊆ ci1 ∪ rep1 := by
    intro x hx
    simp only [ci1, ct1, rep1, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
    rcases hx with hkc | hrp
    · exact Or.inl (Or.inl hkc)
    · by_cases hct : x ∈ tok.crashed ∧ x ∉ nd.knownCrashed
      · exact Or.inl (Or.inr hct)
      · exact Or.inr ⟨hrp, hct⟩
  by_cases hann1 : blk1 = i ∧ sumI = 0
  · rw [FTState.recvTokenState_of_announce1 s i tok hann1]
    exact ftBaseInv_of_announce_upd hinv i
      { nd with black := blk1, knownCrashed := ci1, report := rep1 } (s.tokens.erase (i, tok))
      rfl rfl Finset.subset_union_left hci1_sub hdisj1
      ((hinv.lastTok_crashed_sub i).trans hsub_old_union)
      (fun p hp => Multiset.mem_of_mem_erase hp) hself1
      (fun x hx => hsub_old_union (hinv.next_between_mem i x hx))
      (fun hs x hx => hsub_old_union (hinv.next_eq_self_all i hs x hx))
      (hinv.lastTok_seq_eq i)
  · by_cases hns_self : needNS = true ∧ nxt1 = i
    · rw [FTState.recvTokenState_of_announce2 s i tok hann1 hns_self]
      have hneed : nd.next ∈ ct1 := of_decide_eq_true hns_self.1
      have hspec := nextAliveFrom_spec (i := i) (start := nd.next) (skip := ci1 ∪ rep1)
        hself1 (fun x hx => hsub_old_union (hinv.next_between_mem i x hx))
        (Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ hneed)))
      have hnxt_eq_i : nextAliveFrom nd.next (ci1 ∪ rep1) = i := by
        have := hns_self.2; simp only [nxt1, hns_self.1, ↓reduceIte] at this; exact this
      exact ftBaseInv_of_announce_upd hinv i
        { nd with black := blk1, next := i, knownCrashed := ci1 ∪ rep1, report := ∅ }
        (s.tokens.erase (i, tok)) rfl rfl
        (Finset.subset_union_left.trans Finset.subset_union_left)
        (by simpa using hci1_sub) (by simp)
        (by simpa using (hinv.lastTok_crashed_sub i).trans hsub_old_union)
        (fun p hp => Multiset.mem_of_mem_erase hp) (by simpa using hself1)
        (fun _ hx => absurd hx.2 (by simp))
        (fun _ x hx => by simpa using hspec.2.2.1 hnxt_eq_i x hx)
        (fun _ hn => absurd rfl hn)
    · rw [FTState.recvTokenState_of_forward s i tok hann1 hns_self]
      have hnot_ns_self := hns_self
      have hunion2 : ci2 ∪ rep2 = ci1 ∪ rep1 := by unfold ci2 rep2; split_ifs <;> simp
      have hdisj2 : Disjoint ci2 rep2 := by
        unfold ci2 rep2
        split_ifs
        · exact Finset.disjoint_empty_right _
        · exact hdisj1
      have hnxt1_props :
          nxt1 ∉ ci1 ∪ rep1 ∧
          (∀ x, RingBetween i nxt1 x → x ∈ ci1 ∪ rep1) ∧
          (nxt1 = i → ∀ x, x ≠ i → x ∈ ci1 ∪ rep1) := by
        by_cases hns : nd.next ∈ ct1
        · have hdec : needNS = true := decide_eq_true hns
          have hspec := nextAliveFrom_spec (i := i) (start := nd.next) (skip := ci1 ∪ rep1)
            hself1 (fun x hx => hsub_old_union (hinv.next_between_mem i x hx))
            (Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ hns)))
          have hnxt_eq : nxt1 = nextAliveFrom nd.next (ci1 ∪ rep1) := by simp [nxt1, hdec]
          rw [hnxt_eq]
          exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
        · have hdec : needNS = false := decide_eq_false hns
          refine ⟨?_,
            fun x hx => hsub_old_union (hinv.next_between_mem i x (by simpa [nxt1, hdec] using hx)),
            fun hs x hx => hsub_old_union (hinv.next_eq_self_all i (by simpa [nxt1, hdec] using hs)
              x hx)⟩
          simp only [nxt1, hdec, Bool.false_eq_true, ↓reduceIte, ci1, rep1, Finset.mem_union,
            Finset.mem_sdiff]
          rintro ((hkc | hct) | ⟨hrp, _⟩)
          · exact hinv.next_notMem_known hann_none i (Finset.mem_union_left _ hkc)
          · exact hns hct
          · exact hinv.next_notMem_known hann_none i (Finset.mem_union_right _ hrp)
      have hnewTok_cr_sub : newTok.crashed ⊆ ci2 ∪ rep2 := by
        rw [hunion2]; unfold newTok; split_ifs
        · exact Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
            Finset.subset_union_right
        · exact Finset.subset_union_right.trans Finset.subset_union_left
      let s1 : FTState N :=
        { s with
          node := Function.update s.node i
            { nd with
              black := i, seq := nd.seq + 1, next := nxt1,
              knownCrashed := ci2, report := rep2, lastTok := newTok }
          tokens := (nxt1, newTok) ::ₘ (s.tokens.erase (i, tok)) }
      have hnn_i : s1.nodeNext i = s.nodeNext i + N := by
        unfold FTState.nodeNext
        simp only [s1, Function.update_self, Nat.add_mul, Nat.one_mul]
        dsimp only [nd]; omega
      have hnn_ne : ∀ u, u ≠ i → s1.nodeNext u = s.nodeNext u := fun u hu => by
        simp [FTState.nodeNext, s1, hu]
      have hnewTok_seq_eq : newTok.seq = (nd.seq + 1) + if nxt1 < i then 1 else 0 := by
        unfold newTok seqT1; split_ifs <;> dsimp only [nd] at * <;> omega
      have hnewTok_prog : FTState.tokProg nxt1 newTok = s.nodeNext i + ringDist i nxt1 := by
        unfold newTok; split_ifs <;> exact ftTokProg_forward s i nxt1 tok hseq_eq _ _ _
      have hwin' : ∀ k a : Fin N, a ∉ s.crashed → s1.nodeNext k < s1.nodeNext a + N := by
        intro k a ha
        by_cases hki : k = i
        · subst hki; rw [hnn_i]
          by_cases hai : a = k
          · subst hai; rw [hnn_i]; have := Nat.pos_of_ne_zero (NeZero.ne N); omega
          · rw [hnn_ne a hai]
            have hlt : s.nodeNext k < s.nodeNext a :=
              lt_of_le_of_ne (hi_min a ha) fun h => hai (ftNodeNext_injective_mod h).symm
            omega
        · rw [hnn_ne k hki]
          by_cases hai : a = i
          · subst hai; rw [hnn_i]; have := hinv.progress_window k a ha; omega
          · rw [hnn_ne a hai]; exact hinv.progress_window k a ha
      have hnewTok_le : ∀ a : Fin N, a ∉ s.crashed →
          FTState.tokProg nxt1 newTok ≤ s1.nodeNext a := by
        intro a ha; rw [hnewTok_prog]
        by_cases hai : a = i
        · subst hai; rw [hnn_i]; exact Nat.add_le_add_left (le_of_lt (ringDist_lt a nxt1)) _
        · rw [hnn_ne a hai]
          rw [ftNodeNext_eq_add_ringDist (hi_min a ha) (hinv.progress_window a i hi_alive)]
          have hd_le : ringDist i nxt1 ≤ ringDist i a := by
            by_contra hgt
            exact ha (hci1_sub (hnxt1_props.2.1 a ⟨(ringDist_pos_iff i a).mpr hai, by omega⟩))
          omega
      change FTBaseInv s1
      refine
        { known_sub_crashed := fun k => by
            by_cases hk : k = i
            · subst hk; simpa [s1, hunion2] using hci1_sub
            · simpa [s1, hk] using hinv.known_sub_crashed k
          disjoint_known_report := fun k => by
            by_cases hk : k = i
            · subst hk; simpa [s1] using hdisj2
            · simpa [s1, hk] using hinv.disjoint_known_report k
          lastTok_crashed_sub := fun k => by
            by_cases hk : k = i
            · subst hk; simpa [s1] using hnewTok_cr_sub
            · simpa [s1, hk] using hinv.lastTok_crashed_sub k
          tok_crashed_sub := fun p hp => by
            simp only [s1, Multiset.mem_cons] at hp
            rcases hp with rfl | hp'
            · exact (hnewTok_cr_sub.trans (by rw [hunion2])).trans hci1_sub
            · exact hinv.tok_crashed_sub p (Multiset.mem_of_mem_erase hp')
          self_notMem_known := fun k => by
            by_cases hk : k = i
            · subst hk; simpa [s1, hunion2] using hself1
            · simpa [s1, hk] using hinv.self_notMem_known k
          next_notMem_known := fun ha k => by
            by_cases hk : k = i
            · subst hk; simpa [s1, hunion2] using hnxt1_props.1
            · simpa [s1, hk] using hinv.next_notMem_known ha k
          next_between_mem := fun k x hx => by
            by_cases hk : k = i
            · subst hk; simpa [s1, hunion2] using hnxt1_props.2.1 x (by simpa [s1] using hx)
            · simpa [s1, hk] using hinv.next_between_mem k x (by simpa [s1, hk] using hx)
          next_eq_self_all := fun k hs x hx => by
            by_cases hk : k = i
            · subst hk; simpa [s1, hunion2] using hnxt1_props.2.2 (by simpa [s1] using hs) x hx
            · simpa [s1, hk] using hinv.next_eq_self_all k (by simpa [s1, hk] using hs) x hx
          lastTok_seq_eq := fun k hp hn => by
            by_cases hk : k = i
            · subst hk; simpa [s1] using hnewTok_seq_eq
            · simpa [s1, hk] using
                hinv.lastTok_seq_eq k (by simpa [s1, hk] using hp) (by simpa [s1, hk] using hn)
          seq_zero_known := fun k hz ha => by
            by_cases hk : k = i
            · subst hk; simp [s1] at hz
            · simpa [s1, hk] using hinv.seq_zero_known k (by simpa [s1, hk] using hz) ha
          progress_window := hwin'
          tok_progress_le := fun p hp => by
            simp only [s1, Multiset.mem_cons] at hp
            rcases hp with rfl | hp'
            · exact ⟨by rw [hnewTok_seq_eq]; omega, hnewTok_le⟩
            · obtain ⟨h1, h2⟩ := hinv.tok_progress_le p (Multiset.mem_of_mem_erase hp')
              refine ⟨h1, fun a ha => ?_⟩
              by_cases hai : a = i
              · subst hai; rw [hnn_i]; have := h2 a ha; omega
              · rw [hnn_ne a hai]; exact h2 a ha
          count_diag := fun k => by
            by_cases hk : k = i
            · subst hk; simp [s1, nd, hinv.count_diag k]
            · simp [s1, hk, hinv.count_diag k]
          basicMsg_ok := fun m hm => by
            obtain ⟨hne, hle⟩ := hinv.basicMsg_ok m hm
            refine ⟨hne, ?_⟩
            by_cases hmi : m.src = i
            · rw [hmi, hnn_i]; rw [hmi] at hle; omega
            · rw [hnn_ne m.src hmi]; exact hle
          pair_conservation := fun a b hab h1 h2 => by
            have hcnt : ∀ u, (s1.node u).count = (s.node u).count := fun u => by
              by_cases hu : u = i <;> simp [s1, hu, nd]
            have hkc_grow : ∀ u, (s.node u).knownCrashed ⊆ (s1.node u).knownCrashed := fun u => by
              by_cases hu : u = i
              · subst hu
                intro x hx
                simp only [s1, Function.update_self, ci2]
                split_ifs
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
                · exact Finset.mem_union_left _ hx
              · simp [s1, hu]
            simpa [hcnt] using hinv.pair_conservation a b hab
              (fun h => h1 (hkc_grow a h)) (fun h => h2 (hkc_grow b h))
          token_recovery := fun _ p x hp hx hpx _ hmax => ?_ }
      have hxi : x = i := by
        have hle := hmax i hi_alive
        by_contra hne
        rw [hnn_ne x hne, hnn_i] at hle
        have := hinv.progress_window x i hi_alive
        omega
      subst hxi
      by_cases hnp : nxt1 = p
      · subst hnp
        refine Or.inl ⟨newTok, Multiset.mem_cons_self _ _, ?_⟩
        rw [hnewTok_prog, hnn_ne nxt1 hpx]
        exact (ftNodeNext_eq_add_ringDist (hi_min nxt1 hp)
          (hinv.progress_window nxt1 x hi_alive)).symm
      · exact Or.inr (by simpa [s1] using hnp)

/-- `FTBaseInv` is preserved by every single transition of `ftLTS N`. -/
theorem ftBaseInv_trInv [NeZero N] : (ftLTS N).TrInv (FTBaseInv (N := N)) := by
  intro s a s' htr hinv
  cases a with
  | internal i =>
    obtain ⟨_, rfl⟩ := ftTr_internal_iff.mp htr; exact hinv
  | postAnnounceIdle =>
    obtain ⟨_, rfl⟩ := ftTr_postAnnounceIdle_iff.mp htr; exact hinv
  | becomePassive i =>
    obtain ⟨_, rfl⟩ := ftTr_becomePassive_iff.mp htr
    exact ftBaseInv_of_single_node_upd hinv i { s.node i with active := false } s.tokens
      rfl rfl rfl (hinv.known_sub_crashed i) (hinv.disjoint_known_report i)
      (hinv.lastTok_crashed_sub i) hinv.tok_crashed_sub (hinv.self_notMem_known i)
      (fun ha => hinv.next_notMem_known ha i) (hinv.next_between_mem i)
      (hinv.next_eq_self_all i) (hinv.lastTok_seq_eq i) hinv.tok_progress_le
      (fun ha p x hp hx hpx hmin hmax => by
        have hnx : ∀ u, (Function.update s.node i { s.node i with active := false } u).next =
            (s.node u).next := fun u => by by_cases hu : u = i <;> simp [hu]
        simpa [hnx] using hinv.token_recovery ha p x hp hx hpx hmin hmax)
  | sendBasic src dst =>
    obtain ⟨⟨_, _, hne, _⟩, rfl⟩ := ftTr_sendBasic_iff.mp htr
    exact ftBaseInv_step_sendBasic hinv hne
  | recvBasic src dst mSeq =>
    obtain ⟨⟨_, hmem⟩, rfl⟩ := ftTr_recvBasic_iff.mp htr
    exact ftBaseInv_step_recvBasic hinv hmem
  | crash c =>
    obtain ⟨hc_alive, rfl⟩ := ftTr_crash_iff.mp htr
    exact ftBaseInv_step_crash hinv hc_alive
  | discardToken i tok =>
    obtain ⟨⟨_, hmem, hseq_ne⟩, rfl⟩ := ftTr_discardToken_iff.mp htr
    refine ftBaseInv_of_same_node hinv s.crashed s.basicMsgs (s.tokens.erase (i, tok))
      Finset.Subset.rfl
      (fun p hp => hinv.tok_crashed_sub p (Multiset.mem_of_mem_erase hp))
      (fun p hp => hinv.tok_progress_le p (Multiset.mem_of_mem_erase hp))
      hinv.basicMsg_ok hinv.pair_conservation (fun hann p x hp hx hpx hmin hmax => by
          rcases hinv.token_recovery hann p x hp hx hpx hmin hmax with ⟨tok', hmem', hprog'⟩ | hne
          · refine Or.inl ⟨tok', ?_, hprog'⟩
            have hne_pair : (p, tok') ≠ (i, tok) := by
              intro heq
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact hseq_ne ((ftTokProg_eq_nodeNext_iff
                (hinv.tok_progress_le (p, tok') hmem').1).mp hprog')
            exact (Multiset.mem_erase_of_ne hne_pair).mpr hmem'
          · exact Or.inr hne)
  | soleSurvivorAnnounce i =>
    obtain ⟨_, rfl⟩ := ftTr_soleSurvivorAnnounce_iff.mp htr
    exact ftBaseInv_of_announce_upd hinv i
      { s.node i with knownCrashed := (s.node i).knownCrashed ∪ (s.node i).report, report := ∅ }
      s.tokens rfl rfl Finset.subset_union_left (by simpa using hinv.known_sub_crashed i) (by simp)
      (by simpa using hinv.lastTok_crashed_sub i) (fun _ h => h)
      (by simpa using hinv.self_notMem_known i) (by simpa using hinv.next_between_mem i)
      (by simpa using hinv.next_eq_self_all i) (hinv.lastTok_seq_eq i)
  | failureDetector i j =>
    obtain ⟨⟨hi_alive, hj_cr, hj_new⟩, rfl⟩ := ftTr_failureDetector_iff.mp htr
    exact ftBaseInv_step_fd hinv hi_alive hj_cr hj_new
  | recvToken i tok =>
    obtain ⟨⟨hi_alive, hmem_tok, hseq_eq, _, hann_none⟩, rfl⟩ := ftTr_recvToken_iff.mp htr
    exact ftBaseInv_step_recvToken hinv hi_alive hmem_tok hseq_eq hann_none

/-- Every reachable configuration of `ftLTS N` satisfies `FTBaseInv`. -/
theorem ftReachable_baseInv [NeZero N] {initActive : Fin N → Bool} {s : FTState N}
    (hr : FTReachable initActive s) : FTBaseInv s := by
  obtain ⟨tr, hmtr⟩ := hr
  exact LTS.mtrInv_of_trInv (ftBaseInv_trInv (N := N)) _ tr s hmtr (ftBaseInv_init initActive)

end FTBaseInvProof

end Papers.arxiv_2602_00272
