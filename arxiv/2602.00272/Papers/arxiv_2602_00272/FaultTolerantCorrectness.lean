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

public import Papers.arxiv_2602_00272.FaultTolerantSafety
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Multiset.Filter

/-!
# Liveness, Perfect Failure Detector Bridge, and Full Correctness (Theorem 2)

This module proves the **Liveness** half and full statement of **Theorem 2** (`main.tex:519-534`)
in Wan Fokkink, Georgios Karlos, and Andy S. Tatman, *A Fault-Tolerant Version of Safra's
Termination Detection Algorithm* (`arXiv:2602.00272`), bridging `ftLTS N` directly to the
Chandra–Toueg failure-detector hierarchy (`Cslib.Distributed.FailureDetectors`) from
`CslibFrontier`.

## Main definitions

* `Papers.arxiv_2602_00272.FTStabilized`: post-termination configuration in which every alive
  node has detected every crashed node (`s.crashed ⊆ Crashed_a ∪ Report_a`).
* `Papers.arxiv_2602_00272.FTFair`: weak fairness for sole-survivor announcement and reliable
  asynchronous token delivery (`main.tex:134,374,455`).

## Main results

* `Papers.arxiv_2602_00272.ft_strongAccuracy`: every infinite execution of `ftLTS N` starting
  from `ftInitState initActive` automatically satisfies Chandra–Toueg `StrongAccuracy`.
* `Papers.arxiv_2602_00272.ft_liveness_bounded`: from any reachable stabilized configuration with
  at least one alive node, there exists a crash-free execution of at most `3 * N + 1` token/announce
  steps reaching an announced configuration with an alive announcer.
* `Papers.arxiv_2602_00272.ft_liveness_omega`: for every fair infinite execution of `ftLTS N`
  with a Perfect Failure Detector (`IsPerfect`) and at least one correct node
  (`F.Correct.Nonempty`), if termination occurs then some alive node eventually announces.
* `Papers.arxiv_2602_00272.fault_tolerant_safra_correct`: **Theorem 2** (`main.tex:519-521`),
  combining Safety (`ft_safety`), point-of-announcement Safety (`ft_safety_at_announce`),
  `StrongAccuracy`, finite bounded-drain Liveness, and Liveness under `IsPerfect`.
* `Papers.arxiv_2602_00272.fault_tolerant_safra_nonvacuity`: concrete non-degenerate 3-node
  faulty fair infinite execution (extending `example2Trace`) jointly witnessing all hypotheses of
  `ft_liveness_omega` and `fault_tolerant_safra_correct`.
-/

public section

namespace Papers.arxiv_2602_00272

open Cslib
open Cslib.Distributed.FailureDetectors

section FTLivenessDefs

variable {N : ℕ}

/-- A configuration is stabilized when the basic computation has terminated and every alive node
has recorded every crashed node in `Crashed_a ∪ Report_a`. -/
@[expose]
def FTStabilized (s : FTState N) : Prop :=
  s.Terminated ∧
    ∀ a : Fin N, a ∉ s.crashed → s.crashed ⊆ (s.node a).knownCrashed ∪ (s.node a).report

/-- Asynchronous channel and sole-survivor fairness for infinite executions of `ftLTS N`
(`main.tex:134,374,455`):
1. If an alive passive node has `next_i = i` (sole survivor) prior to announcement, it eventually
   executes `soleSurvivorAnnounce i` (unless it crashes, becomes active, or announcement occurs).
2. Every in-transit token `(i, tok)` addressed to an alive passive node is eventually delivered
   (`recvToken i tok` or stale `discardToken i tok`) unless `i` crashes, becomes active, or
   announcement occurs. -/
@[expose]
def FTFair (ss : ωSequence (FTState N)) (μs : ωSequence (FTAction N)) : Prop :=
  (∀ t : ℕ, ∀ i : Fin N,
    (ss t).announced = none → i ∉ (ss t).crashed → ((ss t).node i).next = i →
      ((ss t).node i).active = false →
      ∃ t' : ℕ, t ≤ t' ∧ ((ss t').announced.isSome ∨ μs t' = .soleSurvivorAnnounce i ∨
        i ∈ (ss t').crashed ∨ ((ss t').node i).active = true)) ∧
  (∀ t : ℕ, ∀ i : Fin N, ∀ tok : FTToken N,
    (ss t).announced = none → i ∉ (ss t).crashed →
      (i, tok) ∈ (ss t).tokens → ((ss t).node i).active = false →
      ∃ t' : ℕ, t ≤ t' ∧ ((ss t').announced.isSome ∨ μs t' = .recvToken i tok ∨
        μs t' = .discardToken i tok ∨ i ∈ (ss t').crashed ∨ ((ss t').node i).active = true))

end FTLivenessDefs

section FTLivenessHelpers

variable {N : ℕ}

/-- Once an announcement has occurred (`s.announced = some i`), it persists across every transition
in `ftLTS N`. -/
theorem ftTr_announced_of_some [NeZero N] {s s' : FTState N} {a : FTAction N} {i : Fin N}
    (htr : (ftLTS N).Tr s a s') (hann : s.announced = some i) : s'.announced = some i := by
  cases a with
  | internal _ => obtain ⟨_, rfl⟩ := ftTr_internal_iff.mp htr; exact hann
  | postAnnounceIdle => obtain ⟨_, rfl⟩ := ftTr_postAnnounceIdle_iff.mp htr; exact hann
  | becomePassive _ =>
    obtain ⟨_, rfl⟩ := ftTr_becomePassive_iff.mp htr; exact hann
  | sendBasic _ _ =>
    obtain ⟨_, rfl⟩ := ftTr_sendBasic_iff.mp htr; exact hann
  | recvBasic _ _ _ =>
    obtain ⟨_, rfl⟩ := ftTr_recvBasic_iff.mp htr; simpa using hann
  | crash _ =>
    obtain ⟨_, rfl⟩ := ftTr_crash_iff.mp htr; exact hann
  | discardToken _ _ =>
    obtain ⟨_, rfl⟩ := ftTr_discardToken_iff.mp htr; exact hann
  | failureDetector _ _ =>
    obtain ⟨_, rfl⟩ := ftTr_failureDetector_iff.mp htr; simpa using hann
  | soleSurvivorAnnounce _ =>
    obtain ⟨⟨_, _, _, hnone⟩, _⟩ := ftTr_soleSurvivorAnnounce_iff.mp htr
    rw [hann] at hnone; cases hnone
  | recvToken _ _ =>
    obtain ⟨⟨_, _, _, _, hnone⟩, _⟩ := ftTr_recvToken_iff.mp htr
    rw [hann] at hnone; cases hnone

/-- Every prefix state `ss t` of an infinite execution starting from `ftInitState initActive` is
reachable (`FTReachable initActive (ss t)`). -/
theorem ftOmegaExecution_reachable [NeZero N] {initActive : Fin N → Bool}
    {ss : ωSequence (FTState N)} {μs : ωSequence (FTAction N)}
    (hexec : (ftLTS N).OmegaExecution ss μs) (hinit : ss 0 = ftInitState initActive) (t : ℕ) :
    FTReachable initActive (ss t) := by
  induction t with
  | zero => rw [hinit]; exact FTReachable.init initActive
  | succ k ih => exact ih.step (hexec k)

/-- **Strong Accuracy (`ChandraToueg96`, `main.tex:146`)**: in every infinite execution of
`ftLTS N` starting from `ftInitState initActive`, no alive node is ever suspected by any alive
node (`Crashed_q ∪ Report_q ⊆ s.crashed`). -/
theorem ft_strongAccuracy [NeZero N] {initActive : Fin N → Bool}
    {ss : ωSequence (FTState N)} {μs : ωSequence (FTAction N)}
    (hexec : (ftLTS N).OmegaExecution ss μs) (hinit : ss 0 = ftInitState initActive) :
    StrongAccuracy (ftFailurePattern hexec) (ftDetectorHistory ss) := by
  intro t p hp q _ hmem
  have hinv := ftReachable_baseInv (ftOmegaExecution_reachable hexec hinit t)
  exact hp (hinv.known_sub_crashed q hmem)

/-- In a stabilized configuration with a single alive node `a`, `next_a = a`, enabling
`soleSurvivorAnnounce a`. -/
private theorem ftStabilized_sole_next_eq_self [NeZero N] {s : FTState N}
    (hinv : FTBaseInv s) (hstab : FTStabilized s) (hann : s.announced = none)
    {a : Fin N} (ha : a ∉ s.crashed) (huniq : ∀ b : Fin N, b ∉ s.crashed → b = a) :
    (s.node a).next = a := by
  by_contra hne
  have hcr : (s.node a).next ∈ s.crashed := by
    by_contra halive
    exact hne (huniq _ halive)
  exact hinv.next_notMem_known hann a (hstab.2 a ha hcr)

/-- In a stabilized configuration with at least two alive nodes, the alive minimizer `p` and alive
maximizer `x` of `nodeNext` satisfy `(s.node x).next = p`, so by `FTBaseInv.token_recovery` a
current token `(p, tok)` is guaranteed to be in transit to `p`. -/
private theorem ftStabilized_exists_current_token [NeZero N] {s : FTState N}
    (hinv : FTBaseInv s) (hstab : FTStabilized s) (hann : s.announced = none)
    (hcard : 2 ≤ (Finset.univ \ s.crashed).card) :
    ∃ p : Fin N, ∃ tok : FTToken N,
      p ∉ s.crashed ∧ (∀ a : Fin N, a ∉ s.crashed → s.nodeNext p ≤ s.nodeNext a) ∧
      (p, tok) ∈ s.tokens ∧ tok.seq = (s.node p).seq + 1 := by
  let Alive := Finset.univ \ s.crashed
  have hcardA : 2 ≤ Alive.card := hcard
  have hne : Alive.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp_mem, hp_min⟩ := Finset.exists_min_image Alive (fun a => s.nodeNext a) hne
  obtain ⟨x, hx_mem, hx_max⟩ := Finset.exists_max_image Alive (fun a => s.nodeNext a) hne
  have hp_alive : p ∉ s.crashed := (Finset.mem_sdiff.mp hp_mem).2
  have hx_alive : x ∉ s.crashed := (Finset.mem_sdiff.mp hx_mem).2
  have hp_min' : ∀ a, a ∉ s.crashed → s.nodeNext p ≤ s.nodeNext a := fun a ha =>
    hp_min a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)
  have hx_max' : ∀ a, a ∉ s.crashed → s.nodeNext a ≤ s.nodeNext x := fun a ha =>
    hx_max a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)
  have hpx : p ≠ x := by
    intro heq; subst heq
    obtain ⟨b, hb_mem, hbp⟩ := Finset.exists_mem_ne (by omega : 1 < Alive.card) p
    have hb_alive : b ∉ s.crashed := (Finset.mem_sdiff.mp hb_mem).2
    have h1 := hp_min' b hb_alive
    have h2 := hx_max' b hb_alive
    exact hbp (ftNodeNext_injective_mod (le_antisymm h2 h1))
  have hnext_eq : (s.node x).next = p := by
    let y := (s.node x).next
    have hy_alive : y ∉ s.crashed := fun hcr =>
      hinv.next_notMem_known hann x (hstab.2 x hx_alive hcr)
    have hyx : y ≠ x := fun hself =>
      hp_alive (hinv.known_sub_crashed x (hinv.next_eq_self_all x hself p hpx))
    by_contra hyp
    have hlt_py : s.nodeNext p < s.nodeNext y :=
      lt_of_le_of_ne (hp_min' y hy_alive) fun h => hyp (ftNodeNext_injective_mod h.symm)
    have hlt_yx : s.nodeNext y < s.nodeNext x :=
      lt_of_le_of_ne (hx_max' y hy_alive) fun h => hyx (ftNodeNext_injective_mod h)
    have hpy_eq := ftNodeNext_eq_add_ringDist (le_of_lt hlt_py) (hinv.progress_window y p hp_alive)
    have hpx_eq := ftNodeNext_eq_add_ringDist (le_of_lt (lt_trans hlt_py hlt_yx))
      (hinv.progress_window x p hp_alive)
    have hsymm := ringDist_add_symm hpx
    have hd_lt : ringDist p y < ringDist p x := by omega
    have hadd := ringDist_add_of_gt (i := p) (j := x) (k := y) hd_lt
    have hpos_py : 0 < ringDist p y := (ringDist_pos_iff p y).mpr hyp
    have hbet : RingBetween x y p :=
      ⟨(ringDist_pos_iff x p).mpr hpx, by omega⟩
    exact hp_alive (hinv.known_sub_crashed x (hinv.next_between_mem x p hbet))
  rcases hinv.token_recovery hann p x hp_alive hx_alive hpx hp_min' hx_max' with
    ⟨tok, hmem, hprog⟩ | hne_next
  · have hseq1 := (hinv.tok_progress_le (p, tok) hmem).1
    exact ⟨p, tok, hp_alive, hp_min', hmem, (ftTokProg_eq_nodeNext_iff hseq1).mp hprog⟩
  · exact absurd hnext_eq hne_next

/-- Drain invariant tracking post-stabilization progress once crashes have frozen at `C` and
termination holds (`M₀` is the initial maximum `nodeNext` among `Alive = Finset.univ \ C`). -/
private structure FTDrainInv (M₀ : ℕ) (C : Finset (Fin N)) (s : FTState N) : Prop where
  crashed_eq : s.crashed = C
  stabilized : FTStabilized s
  round1 : ∀ a : Fin N, a ∉ C → M₀ < s.nodeNext a →
    (s.node a).knownCrashed = C ∧ (s.node a).report = ∅ ∧ (s.node a).black = a
  tok_hor_bound : ∀ p ∈ s.tokens, s.IsCurrentTok p.1 p.2 →
    M₀ + N < FTState.tokProg p.1 p.2 →
    FTState.tokHorizon p.1 p.2 ≤ max (FTState.tokProg p.1 p.2) (M₀ + 2 * N)
  tok_count_synced : ∀ p ∈ s.tokens, s.IsCurrentTok p.1 p.2 →
    ∀ j : Fin N, j ∉ C → M₀ + N < s.nodeNext j →
      p.2.count j = ∑ u ∈ Finset.univ \ C, (s.node j).count u

/-- Remaining per-node non-announcing token visits until announcement (`≤ 3 * |Alive| ≤ 3 * N`). -/
private def ftTokenBudget (M₀ : ℕ) (s : FTState N) : ℕ :=
  if s.announced.isSome then 0
  else ∑ a ∈ Finset.univ \ s.crashed, ((M₀ + 3 * N - 1) - s.nodeNext a) / N

private theorem ftDrainInv_init {s : FTState N} (hstab : FTStabilized s) :
    FTDrainInv ((Finset.univ \ s.crashed).sup (fun a => s.nodeNext a)) s.crashed s := by
  let M₀ := (Finset.univ \ s.crashed).sup (fun a => s.nodeNext a)
  have hle_all : ∀ a : Fin N, a ∉ s.crashed → s.nodeNext a ≤ M₀ := fun a ha =>
    Finset.le_sup (f := fun x => s.nodeNext x) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)
  exact
    { crashed_eq := rfl
      stabilized := hstab
      round1 := fun a ha hgt => absurd hgt (Nat.not_lt.mpr (hle_all a ha))
      tok_hor_bound := fun p _ hcur hgt => by
        have := hle_all p.1 hcur.1; rw [hcur.2] at hgt; omega
      tok_count_synced := fun _ _ _ j hj hgt => by
        have := hle_all j hj; omega }

/-- On a `recvToken` step from a stabilized unannounced state with `FTDrainInv M₀ C s`, either
the step announces termination (`s'.announced = some i`), or it preserves `FTDrainInv M₀ C s'` and
strictly decreases `ftTokenBudget M₀` by at least `1`. -/
private theorem ftDrainInv_step_recvToken [NeZero N] {M₀ : ℕ} {C : Finset (Fin N)}
    {s : FTState N} (hinv : FTBaseInv s) (hdrain : FTDrainInv M₀ C s)
    {i : Fin N} {tok : FTToken N} (hi_alive : i ∉ s.crashed) (hmem_tok : (i, tok) ∈ s.tokens)
    (hseq_eq : tok.seq = (s.node i).seq + 1) (hann_none : s.announced = none)
    (htr : (ftLTS N).Tr s (.recvToken i tok) (s.recvTokenState i tok)) :
    (s.recvTokenState i tok).announced = some i ∨
      (FTDrainInv M₀ C (s.recvTokenState i tok) ∧
        (s.recvTokenState i tok).announced = none ∧
        ftTokenBudget M₀ (s.recvTokenState i tok) + 1 ≤ ftTokenBudget M₀ s) := by
  have hbase' := ftBaseInv_trInv _ _ _ htr hinv
  have htok_prog_i : FTState.tokProg i tok = s.nodeNext i :=
    (ftTokProg_eq_nodeNext_iff (hinv.tok_progress_le (i, tok) hmem_tok).1).mpr hseq_eq
  have hcur_i : s.IsCurrentTok i tok := ⟨hi_alive, htok_prog_i⟩
  have hi_min : ∀ a : Fin N, a ∉ s.crashed → s.nodeNext i ≤ s.nodeNext a := fun a ha =>
    htok_prog_i ▸ (hinv.tok_progress_le (i, tok) hmem_tok).2 a ha
  have hi_notC : i ∉ C := hdrain.crashed_eq ▸ hi_alive
  have hterm' : (s.recvTokenState i tok).Terminated := hdrain.stabilized.1.step htr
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
  have hci1_union_eq : ci1 ∪ rep1 = C := by
    apply Finset.Subset.antisymm
    · intro x hx
      rw [← hdrain.crashed_eq]
      simp only [ci1, ct1, rep1, Finset.mem_union, Finset.mem_sdiff] at hx
      rcases hx with (hkc | ⟨htc, _⟩) | ⟨hrp, _⟩
      · exact hinv.known_sub_crashed i (Finset.mem_union_left _ hkc)
      · exact hinv.tok_crashed_sub (i, tok) hmem_tok htc
      · exact hinv.known_sub_crashed i (Finset.mem_union_right _ hrp)
    · intro x hx
      have hx_old := hdrain.stabilized.2 i hi_alive (hdrain.crashed_eq.symm ▸ hx)
      simp only [ci1, ct1, rep1, Finset.mem_union, Finset.mem_sdiff] at hx_old ⊢
      rcases hx_old with hkc | hrp
      · exact Or.inl (Or.inl hkc)
      · by_cases hct : x ∈ tok.crashed ∧ x ∉ nd.knownCrashed
        · exact Or.inl (Or.inr hct)
        · exact Or.inr ⟨hrp, hct⟩
  by_cases hann1 : blk1 = i ∧ sumI = 0
  · rw [FTState.recvTokenState_of_announce1 s i tok hann1]; exact Or.inl rfl
  · by_cases hns_self : needNS = true ∧ nxt1 = i
    · rw [FTState.recvTokenState_of_announce2 s i tok hann1 hns_self]; exact Or.inl rfl
    · let s1 : FTState N :=
        { s with
          node := Function.update s.node i
            { nd with
              black := i, seq := nd.seq + 1, next := nxt1,
              knownCrashed := ci2, report := rep2, lastTok := newTok }
          tokens := (nxt1, newTok) ::ₘ (s.tokens.erase (i, tok)) }
      have hrt_eq : s.recvTokenState i tok = s1 :=
        FTState.recvTokenState_of_forward s i tok hann1 hns_self
      rw [hrt_eq]
      have hterm1 : s1.Terminated := hrt_eq ▸ hterm'
      have hnn_i : s1.nodeNext i = s.nodeNext i + N := by
        rw [FTState.nodeNext_eq_seq_mul_add, FTState.nodeNext_eq_seq_mul_add]
        simp only [s1, Function.update_self, Nat.add_mul, Nat.one_mul]
        dsimp only [nd]; omega
      have hnn_ne : ∀ u, u ≠ i → s1.nodeNext u = s.nodeNext u := fun u hu => by
        rw [FTState.nodeNext_eq_seq_mul_add, FTState.nodeNext_eq_seq_mul_add]
        simp [s1, hu]
      have hnewTok_prog : FTState.tokProg nxt1 newTok = s.nodeNext i + ringDist i nxt1 := by
        unfold newTok; split_ifs <;> exact ftTokProg_forward s i nxt1 tok hseq_eq _ _ _
      have hci2_eq_C : ci2 = C ∧ rep2 = ∅ := by
        by_cases hrep : rep1 = ∅
        · exact ⟨by simpa [ci2, hrep] using hci1_union_eq, by simp [rep2, hrep]⟩
        · exact ⟨by simp [ci2, hrep, hci1_union_eq], by simp [rep2, hrep]⟩
      have hno_old_cur : ∀ p ∈ s.tokens.erase (i, tok), ¬ s1.IsCurrentTok p.1 p.2 := by
        intro p hp hcur
        rw [FTState.isCurrentTok_iff] at hcur
        have hle := (hinv.tok_progress_le p (Multiset.mem_of_mem_erase hp)).2 i hi_alive
        by_cases hpi : p.1 = i
        · rw [hpi] at hle; rw [hpi, hnn_i] at hcur; have := Nat.pos_of_ne_zero (NeZero.ne N); omega
        · rw [hnn_ne p.1 hpi] at hcur
          have hlt : s.nodeNext i < s.nodeNext p.1 :=
            lt_of_le_of_ne (hi_min p.1 hcur.1) fun h => hpi (ftNodeNext_injective_mod h.symm)
          omega
      -- If `M₀ + 2 * N ≤ s.nodeNext i`, then `blk1 = i ∧ sumI = 0`, contradicting `hann1`.
      have hi_lt_bound : s.nodeNext i < M₀ + 2 * N := by
        by_contra hge
        have hi_gt_M0 : M₀ < s.nodeNext i := by
          have := Nat.pos_of_ne_zero (NeZero.ne N); omega
        obtain ⟨hkc_i, hrp_i, hblk_i⟩ := hdrain.round1 i hi_notC hi_gt_M0
        have hct1_empty : ct1 = ∅ := by
          ext x; simp only [ct1, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and,
            Classical.not_not]
          intro hxt
          rw [show nd.knownCrashed = C from hkc_i, ← hdrain.crashed_eq]
          exact hinv.tok_crashed_sub (i, tok) hmem_tok hxt
        have hci1_C : ci1 = C := by simp [ci1, hct1_empty, hkc_i, nd]
        have hrep1_empty : rep1 = ∅ := by simp [rep1, hct1_empty, hrp_i, nd]
        have htok_blk : tok.black = i := by
          have hhor := hdrain.tok_hor_bound (i, tok) hmem_tok hcur_i
            (by rw [htok_prog_i]; have := Nat.pos_of_ne_zero (NeZero.ne N); omega)
          rw [FTState.tokHorizon_eq_add_ringDist] at hhor
          dsimp only at hhor
          rw [htok_prog_i] at hhor
          have hmax : max (s.nodeNext i) (M₀ + 2 * N) = s.nodeNext i := max_eq_left (by omega)
          rw [hmax] at hhor
          exact (ringDist_eq_zero_iff i tok.black).mp (by omega)
        have hblk1_i : blk1 = i := by
          unfold blk1
          rw [show nd.black = i from hblk_i, htok_blk]
          exact furthest_idem i i
        have hsumI_zero : sumI = 0 := by
          unfold sumI
          rw [hci1_C]
          have htc : tokCount1 =
              Function.update tok.count i (∑ u ∈ Finset.univ \ C, (s.node i).count u) := by
            simp [tokCount1, hrep1_empty, hci1_C, nd]
          rw [htc]
          have hcongr : ∑ j ∈ Finset.univ \ C,
              Function.update tok.count i (∑ u ∈ Finset.univ \ C, (s.node i).count u) j =
              ∑ j ∈ Finset.univ \ C, ∑ u ∈ Finset.univ \ C, (s.node j).count u := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjC : j ∉ C := (Finset.mem_sdiff.mp hj).2
            by_cases hji : j = i
            · subst hji; simp
            · rw [Function.update_of_ne hji]
              have hj_ge := hi_min j (hdrain.crashed_eq.symm ▸ hjC)
              exact hdrain.tok_count_synced (i, tok) hmem_tok hcur_i j hjC
                (by have := Nat.pos_of_ne_zero (NeZero.ne N); omega)
          rw [hcongr]
          have hU : ∀ a ∈ Finset.univ \ C, ∀ b ∈ Finset.univ \ C,
              b ∉ (s.node a).knownCrashed := fun a ha b hb => by
            have haC : a ∉ C := (Finset.mem_sdiff.mp ha).2
            have hbC : b ∉ C := (Finset.mem_sdiff.mp hb).2
            have ha_gt : M₀ < s.nodeNext a := by
              have := hi_min a (hdrain.crashed_eq.symm ▸ haC); omega
            rw [(hdrain.round1 a haC ha_gt).1]; exact hbC
          rw [hinv.sum_count_eq_card_basicMsgs (Finset.univ \ C) hU]
          have hcard0 : (s.basicMsgs.filter fun m =>
              m.src ∈ Finset.univ \ C ∧ m.dst ∈ Finset.univ \ C).card = 0 := by
            rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
            intro m hm ⟨hsrcU, hdstU⟩
            have hsrcC : m.src ∉ C := (Finset.mem_sdiff.mp hsrcU).2
            have hdstC : m.dst ∉ C := (Finset.mem_sdiff.mp hdstU).2
            rcases hdrain.stabilized.1.2 m hm with hdst_cr | hsrc_kc
            · exact hdstC (hdrain.crashed_eq ▸ hdst_cr)
            · have hdst_gt : M₀ < s.nodeNext m.dst := by
                have := hi_min m.dst (hdrain.crashed_eq.symm ▸ hdstC); omega
              rw [(hdrain.round1 m.dst hdstC hdst_gt).1] at hsrc_kc
              exact hsrcC hsrc_kc
          rw [hcard0]; rfl
        exact hann1 ⟨hblk1_i, hsumI_zero⟩
      -- Now prove `FTDrainInv M₀ C s1 ∧ s1.announced = none ∧ budget drops by ≥ 1`!
      refine Or.inr ⟨?_, hann_none, ?_⟩
      · refine
          { crashed_eq := hdrain.crashed_eq
            stabilized := ⟨hterm1, fun a ha => by
              by_cases hai : a = i
              · subst hai; simp [s1, hci2_eq_C.1, hci2_eq_C.2, hdrain.crashed_eq]
              · simpa [s1, hai] using hdrain.stabilized.2 a ha⟩
            round1 := fun a ha hgt => by
              by_cases hai : a = i
              · subst hai; simp [s1, hci2_eq_C.1, hci2_eq_C.2]
              · rw [hnn_ne a hai] at hgt
                simpa [s1, hai] using hdrain.round1 a ha hgt
            tok_hor_bound := fun p hp hcur hgt => ?_
            tok_count_synced := fun p hp hcur j hj hgt => ?_ }
        · simp only [s1, Multiset.mem_cons] at hp
          rcases hp with rfl | hp'
          · have hhi_gt_M0 : M₀ < s.nodeNext i := by
              rw [hnewTok_prog] at hgt
              have := ringDist_lt i nxt1; omega
            obtain ⟨hkc_i, hrp_i, hblk_i⟩ := hdrain.round1 i hi_notC hhi_gt_M0
            have hct1_empty : ct1 = ∅ := by
              ext x; simp only [ct1, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and,
                Classical.not_not]
              intro hxt; rw [show nd.knownCrashed = C from hkc_i, ← hdrain.crashed_eq]
              exact hinv.tok_crashed_sub (i, tok) hmem_tok hxt
            have hrep1_empty : rep1 = ∅ := by simp [rep1, hct1_empty, hrp_i, nd]
            have hneed_false : needNS = false := by simp [needNS, hct1_empty]
            have hblk1_eq : blk1 = tok.black := by
              unfold blk1; rw [show nd.black = i from hblk_i]
              exact furthest_self_left i tok.black
            have hnewTok_blk : newTok.black = furthest i tok.black nxt1 := by
              simp [newTok, hrep1_empty, blk2, hneed_false, hblk1_eq]
            rw [FTState.tokHorizon_eq_add_ringDist, hnewTok_blk]
            by_cases hle_dist : ringDist i tok.black ≤ ringDist i nxt1
            · rw [furthest_eq_right_of_ringDist_le hle_dist, ringDist_self, add_zero]
              exact le_max_left _ _
            · rw [furthest_eq_left_of_ringDist_gt (Nat.lt_of_not_le hle_dist), hnewTok_prog]
              have hadd := ringDist_add_of_le (show ringDist i nxt1 ≤ ringDist i tok.black by omega)
              have hhor_eq : s.nodeNext i + ringDist i nxt1 + ringDist nxt1 tok.black =
                  FTState.tokHorizon i tok := by
                rw [FTState.tokHorizon_eq_add_ringDist, htok_prog_i]; omega
              rw [hhor_eq, ← hnewTok_prog]
              by_cases hle_M1 : s.nodeNext i ≤ M₀ + N
              · have : FTState.tokHorizon i tok ≤ M₀ + 2 * N := by
                  rw [FTState.tokHorizon_eq_add_ringDist, htok_prog_i]
                  have := ringDist_lt i tok.black; omega
                exact le_trans this (le_max_right _ _)
              · have hih := hdrain.tok_hor_bound (i, tok) hmem_tok hcur_i
                  (by rw [htok_prog_i]; omega)
                rw [htok_prog_i] at hih
                have hprog_ge : s.nodeNext i ≤ FTState.tokProg nxt1 newTok := by
                  rw [hnewTok_prog]; omega
                exact le_trans hih (max_le_max hprog_ge le_rfl)
          · exact absurd hcur (hno_old_cur p hp')
        · simp only [s1, Multiset.mem_cons] at hp
          rcases hp with rfl | hp'
          · by_cases hji : j = i
            · subst hji
              rw [hnn_i] at hgt
              obtain ⟨hkc_j, hrp_j, _⟩ := hdrain.round1 j hj (by omega)
              have hct1_empty : ct1 = ∅ := by
                ext x; simp only [ct1, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and,
                  Classical.not_not]
                intro hxt; rw [show nd.knownCrashed = C from hkc_j, ← hdrain.crashed_eq]
                exact hinv.tok_crashed_sub (j, tok) hmem_tok hxt
              have hci1_C : ci1 = C := by simp [ci1, hct1_empty, hkc_j, nd]
              have hrep1_empty : rep1 = ∅ := by simp [rep1, hct1_empty, hrp_j, nd]
              simp [s1, newTok, tokCount1, hrep1_empty, hci1_C, nd]
            · rw [hnn_ne j hji] at hgt
              have hcnt_j : newTok.count j = tok.count j := by
                unfold newTok tokCount1
                split_ifs <;> simp [hji]
              rw [hcnt_j]
              simpa [s1, hji] using hdrain.tok_count_synced (i, tok) hmem_tok hcur_i j hj hgt
          · exact absurd hcur (hno_old_cur p hp')
      · -- Budget strictly decreases by `1`!
        unfold ftTokenBudget
        have hann1 : s1.announced = none := hann_none
        have hcr1 : s1.crashed = s.crashed := rfl
        simp only [hann_none, hann1, hcr1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        have hiU : i ∈ Finset.univ \ s.crashed := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_alive⟩
        rw [← Finset.add_sum_erase _ _ hiU, ← Finset.add_sum_erase _ _ hiU]
        have hrest :
            ∑ a ∈ (Finset.univ \ s.crashed).erase i, ((M₀ + 3 * N - 1) - s1.nodeNext a) / N =
            ∑ a ∈ (Finset.univ \ s.crashed).erase i, ((M₀ + 3 * N - 1) - s.nodeNext a) / N :=
          Finset.sum_congr rfl fun a ha => by rw [hnn_ne a (Finset.ne_of_mem_erase ha)]
        rw [hrest, hnn_i]
        have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
        have hsub : (M₀ + 3 * N - 1) - s.nodeNext i =
            ((M₀ + 3 * N - 1) - (s.nodeNext i + N)) + N := by omega
        rw [hsub, Nat.add_div_right _ hNpos]
        omega

/-- Crash-free steps from an unannounced stabilized state with `FTDrainInv M₀ C s` either announce,
or preserve `FTDrainInv M₀ C` with nonincreasing `ftTokenBudget M₀`. -/
private theorem ftDrainInv_step_same_crashed [NeZero N] {M₀ : ℕ} {C : Finset (Fin N)}
    {s s' : FTState N} {a : FTAction N}
    (hinv : FTBaseInv s) (hdrain : FTDrainInv M₀ C s)
    (hann : s.announced = none) (htr : (ftLTS N).Tr s a s') (hcr : s'.crashed = C) :
    s'.announced.isSome ∨
      (FTDrainInv M₀ C s' ∧ s'.announced = none ∧
        ftTokenBudget M₀ s' ≤ ftTokenBudget M₀ s) := by
  cases a with
  | internal i =>
    obtain ⟨⟨halive, hact⟩, _⟩ := ftTr_internal_iff.mp htr
    exact absurd (hdrain.stabilized.1.1 i halive) (by simp [hact])
  | becomePassive i =>
    obtain ⟨⟨halive, hact⟩, _⟩ := ftTr_becomePassive_iff.mp htr
    exact absurd (hdrain.stabilized.1.1 i halive) (by simp [hact])
  | sendBasic src _ =>
    obtain ⟨⟨halive, hact, _, _⟩, _⟩ := ftTr_sendBasic_iff.mp htr
    exact absurd (hdrain.stabilized.1.1 src halive) (by simp [hact])
  | postAnnounceIdle =>
    obtain ⟨hnone, _⟩ := ftTr_postAnnounceIdle_iff.mp htr
    simp [hann] at hnone
  | crash c =>
    obtain ⟨hc_alive, rfl⟩ := ftTr_crash_iff.mp htr
    exfalso
    have hmem : c ∈ insert c s.crashed := Finset.mem_insert_self c s.crashed
    exact hc_alive (hdrain.crashed_eq.symm ▸ (hcr ▸ hmem))
  | failureDetector i j =>
    obtain ⟨⟨hi_alive, hj_cr, hj_new⟩, _⟩ := ftTr_failureDetector_iff.mp htr
    exact absurd (hdrain.stabilized.2 i hi_alive hj_cr) hj_new
  | soleSurvivorAnnounce i =>
    obtain ⟨_, rfl⟩ := ftTr_soleSurvivorAnnounce_iff.mp htr
    exact Or.inl (by simp)
  | discardToken i tok =>
    obtain ⟨_, rfl⟩ := ftTr_discardToken_iff.mp htr
    refine Or.inr ⟨?_, hann, le_rfl⟩
    exact
      { crashed_eq := hdrain.crashed_eq
        stabilized := ⟨hdrain.stabilized.1.step htr, hdrain.stabilized.2⟩
        round1 := hdrain.round1
        tok_hor_bound := fun p hp hcur hgt =>
          hdrain.tok_hor_bound p (Multiset.mem_of_mem_erase hp) hcur hgt
        tok_count_synced := fun p hp hcur =>
          hdrain.tok_count_synced p (Multiset.mem_of_mem_erase hp) hcur }
  | recvBasic src dst mSeq =>
    obtain ⟨⟨hdst_alive, hmem⟩, rfl⟩ := ftTr_recvBasic_iff.mp htr
    have hign : src ∈ (s.node dst).knownCrashed :=
      (hdrain.stabilized.1.2 ⟨src, dst, mSeq⟩ hmem).resolve_left hdst_alive
    have heq : s.recvBasicState src dst mSeq =
        { s with basicMsgs := s.basicMsgs.erase ⟨src, dst, mSeq⟩ } :=
      FTState.recvBasicState_of_known s src dst mSeq hign
    rw [heq]
    refine Or.inr ⟨?_, hann, le_rfl⟩
    exact
      { crashed_eq := hdrain.crashed_eq
        stabilized := ⟨heq ▸ hdrain.stabilized.1.step htr, hdrain.stabilized.2⟩
        round1 := hdrain.round1
        tok_hor_bound := hdrain.tok_hor_bound
        tok_count_synced := hdrain.tok_count_synced }
  | recvToken i tok =>
    obtain ⟨⟨hi_alive, hmem_tok, hseq_eq, _, _⟩, rfl⟩ := ftTr_recvToken_iff.mp htr
    rcases ftDrainInv_step_recvToken hinv hdrain hi_alive hmem_tok hseq_eq hann htr with
      hann' | ⟨hd', hn', hb'⟩
    · exact Or.inl (by simp [hann'])
    · exact Or.inr ⟨hd', hn', by omega⟩

end FTLivenessHelpers

section FTMainTheorems

variable {N : ℕ}

/-- **Bounded-Drain Liveness for Fault-Tolerant Safra (`main.tex:519-534`)**: from any reachable
stabilized configuration with at least one alive node, there exists a crash-free execution of at
most `3 * N + 1` steps reaching a configuration where some alive node has announced termination
(or `s` has already announced). -/
theorem ft_liveness_bounded [NeZero N] {initActive : Fin N → Bool} {s : FTState N}
    (hr : FTReachable initActive s) (hstab : FTStabilized s)
    (halive : (Finset.univ \ s.crashed).Nonempty) :
    ∃ tr : List (FTAction N), ∃ s' : FTState N,
      (ftLTS N).MTr s tr s' ∧
      tr.length ≤ 3 * N + 1 ∧
      s'.crashed = s.crashed ∧
      s'.announced.isSome := by
  by_cases hann : s.announced.isSome
  · exact ⟨[], s, LTS.MTr.refl, by simp, rfl, hann⟩
  · have hann_none : s.announced = none := Option.eq_none_iff_forall_ne_some.mpr fun i hi => by
      simp [hi] at hann
    let C := s.crashed
    let Alive := Finset.univ \ C
    by_cases hcard1 : Alive.card = 1
    · obtain ⟨a, ha_mem⟩ := halive
      have ha_alive : a ∉ s.crashed := (Finset.mem_sdiff.mp ha_mem).2
      have huniq : ∀ b, b ∉ s.crashed → b = a := by
        intro b hb
        have hb_mem : b ∈ Alive := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
        have h1 : a = x := Finset.mem_singleton.mp (hx ▸ ha_mem)
        have h2 : b = x := Finset.mem_singleton.mp (hx ▸ hb_mem)
        exact h2.trans h1.symm
      have hnext : (s.node a).next = a :=
        ftStabilized_sole_next_eq_self (ftReachable_baseInv hr) hstab hann_none ha_alive huniq
      have htr : (ftLTS N).Tr s (.soleSurvivorAnnounce a) (s.soleSurvivorAnnounceState a) :=
        ftTr_soleSurvivorAnnounce_iff.mpr ⟨⟨ha_alive, hnext, hstab.1.1 a ha_alive, hann_none⟩, rfl⟩
      exact ⟨[.soleSurvivorAnnounce a], s.soleSurvivorAnnounceState a,
        LTS.MTr.stepL htr LTS.MTr.refl, by simp, rfl, by simp⟩
    · have hcard2 : 2 ≤ Alive.card := by
        have hpos : 0 < Alive.card := Finset.card_pos.mpr halive; omega
      let M₀ := Alive.sup (fun a => s.nodeNext a)
      have hdrain0 : FTDrainInv M₀ C s := ftDrainInv_init hstab
      -- Induction on `k ≥ ftTokenBudget M₀ st`!
      have hind : ∀ (k : ℕ) (st : FTState N),
          FTReachable initActive st → FTDrainInv M₀ C st → st.announced = none →
          ftTokenBudget M₀ st ≤ k →
          ∃ tr : List (FTAction N), ∃ s' : FTState N,
            (ftLTS N).MTr st tr s' ∧ tr.length ≤ k + 1 ∧ s'.crashed = C ∧ s'.announced.isSome := by
        intro k
        induction k with
        | zero =>
          intro st hr_st hd_st hn_st hbud0
          have hcard2' : 2 ≤ (Finset.univ \ st.crashed).card := by
            rw [hd_st.crashed_eq]; exact hcard2
          obtain ⟨p, tok, hp_alive, _, hmem_tok, hseq_eq⟩ :=
            ftStabilized_exists_current_token (ftReachable_baseInv hr_st) hd_st.stabilized hn_st
              hcard2'
          have htr : (ftLTS N).Tr st (.recvToken p tok) (st.recvTokenState p tok) :=
            ftTr_recvToken_iff.mpr
              ⟨⟨hp_alive, hmem_tok, hseq_eq, hd_st.stabilized.1.1 p hp_alive, hn_st⟩, rfl⟩
          rcases ftDrainInv_step_recvToken (ftReachable_baseInv hr_st) hd_st hp_alive hmem_tok
              hseq_eq hn_st htr with hann' | ⟨_, _, hdrop⟩
          · exact ⟨[.recvToken p tok], st.recvTokenState p tok,
              LTS.MTr.stepL htr LTS.MTr.refl, by simp,
              by rw [FTState.recvTokenState_crashed, hd_st.crashed_eq], by simp [hann']⟩
          · exfalso; omega
        | succ k ih =>
          intro st hr_st hd_st hn_st hbud
          have hcard2' : 2 ≤ (Finset.univ \ st.crashed).card := by
            rw [hd_st.crashed_eq]; exact hcard2
          obtain ⟨p, tok, hp_alive, _, hmem_tok, hseq_eq⟩ :=
            ftStabilized_exists_current_token (ftReachable_baseInv hr_st) hd_st.stabilized hn_st
              hcard2'
          have htr : (ftLTS N).Tr st (.recvToken p tok) (st.recvTokenState p tok) :=
            ftTr_recvToken_iff.mpr
              ⟨⟨hp_alive, hmem_tok, hseq_eq, hd_st.stabilized.1.1 p hp_alive, hn_st⟩, rfl⟩
          rcases ftDrainInv_step_recvToken (ftReachable_baseInv hr_st) hd_st hp_alive hmem_tok
              hseq_eq hn_st htr with hann' | ⟨hd', hn', hdrop⟩
          · exact ⟨[.recvToken p tok], st.recvTokenState p tok,
              LTS.MTr.stepL htr LTS.MTr.refl, by simp,
              by rw [FTState.recvTokenState_crashed, hd_st.crashed_eq], by simp [hann']⟩
          · have hbud' : ftTokenBudget M₀ (st.recvTokenState p tok) ≤ k := by omega
            obtain ⟨tr', s', hmtr', hlen', hcr', hann'⟩ :=
              ih (st.recvTokenState p tok) (hr_st.step htr) hd' hn' hbud'
            exact ⟨.recvToken p tok :: tr', s', LTS.MTr.stepL htr hmtr', by simp; omega,
              hcr', hann'⟩
      -- Bound initial budget `ftTokenBudget M₀ s ≤ 3 * N`!
      have hbud0 : ftTokenBudget M₀ s ≤ 3 * N := by
        unfold ftTokenBudget
        simp only [hann_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        have hterm_le : ∀ a ∈ Finset.univ \ s.crashed,
            ((M₀ + 3 * N - 1) - s.nodeNext a) / N ≤ 3 := by
          intro a ha
          have ha_alive : a ∉ s.crashed := (Finset.mem_sdiff.mp ha).2
          have hwin := (ftReachable_baseInv hr).progress_window
          obtain ⟨x, _, hx_eq⟩ := Finset.exists_mem_eq_sup Alive halive (fun u => s.nodeNext u)
          have hlt := hwin x a ha_alive
          have hM0 : M₀ = s.nodeNext x := hx_eq
          have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
          have hlt4 : (M₀ + 3 * N - 1) - s.nodeNext a < N * 4 := by omega
          have := Nat.div_lt_of_lt_mul hlt4
          omega
        calc ∑ a ∈ Finset.univ \ s.crashed, ((M₀ + 3 * N - 1) - s.nodeNext a) / N
            ≤ ∑ _a ∈ Finset.univ \ s.crashed, 3 := Finset.sum_le_sum hterm_le
          _ = (Finset.univ \ s.crashed).card * 3 := by simp [Finset.sum_const]; rfl
          _ ≤ N * 3 := Nat.mul_le_mul_right 3 (by
              have := Finset.card_le_univ (Finset.univ \ s.crashed); simpa using this)
          _ = 3 * N := Nat.mul_comm _ _
      exact hind (3 * N) s hr hdrain0 hann_none hbud0

/-- **Liveness of Fault-Tolerant Safra (`main.tex:144,519-534`)**: in every fair infinite execution
`hexec` of `ftLTS N` starting from `ftInitState initActive` with a Perfect Failure Detector
(`IsPerfect (ftFailurePattern hexec) (ftDetectorHistory ss)`) and at least one correct node
(`(ftFailurePattern hexec).Correct.Nonempty`), if the basic computation terminates at some tick
`t₀`, then eventually some alive node announces termination (`∃ t i, i ∉ (ss t).crashed ∧
(ss t).announced = some i`, and in fact `∃ t ≥ t₀, (ss t).announced.isSome`). -/
theorem ft_liveness_omega [NeZero N] {initActive : Fin N → Bool}
    {ss : ωSequence (FTState N)} {μs : ωSequence (FTAction N)}
    (hexec : (ftLTS N).OmegaExecution ss μs)
    (hinit : ss 0 = ftInitState initActive)
    (hperf : IsPerfect (ftFailurePattern hexec) (ftDetectorHistory ss))
    (hcorr : (ftFailurePattern hexec).Correct.Nonempty)
    (hfair : FTFair ss μs)
    (hterm : ∃ t₀ : ℕ, (ss t₀).Terminated) :
    (∃ t : ℕ, ∃ i : Fin N, i ∉ (ss t).crashed ∧ (ss t).announced = some i) ∧
      (∃ t : ℕ, (∃ t₀ : ℕ, t₀ ≤ t ∧ (ss t₀).Terminated) ∧ (ss t).announced.isSome) := by
  classical
  have hex_ann : ∃ t : ℕ, (ss t).announced.isSome := by
    by_contra hno_ann
    have hall_none : ∀ t : ℕ, (ss t).announced = none := fun t =>
      Option.eq_none_iff_forall_ne_some.mpr fun i hi => hno_ann ⟨t, by simp [hi]⟩
    obtain ⟨t₀, ht₀⟩ := hterm
    obtain ⟨t_stab, ht_stab⟩ := (ftFailurePattern hexec).exists_stabilize
    obtain ⟨t_comp, ht_comp⟩ := hperf.1
    let t₁ := max t₀ (max t_stab t_comp)
    let C := (ss t₁).crashed
    have hcr_const : ∀ t, t₁ ≤ t → (ss t).crashed = C := fun t ht => by
      ext p
      have h1 := (ht_stab t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht)).1 p
      have h2 := (ht_stab t₁ (le_trans (le_max_left _ _) (le_max_right _ _))).1 p
      exact h1.trans h2.symm
    have hterm_ge : ∀ t, t₁ ≤ t → (ss t).Terminated := fun t ht => by
      have hle0 : t₀ ≤ t := le_trans (le_max_left _ _) ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle0
      clear ht hle0
      induction k with
      | zero => simpa using ht₀
      | succ k ih => exact ih.step (hexec (t₀ + k))
    have hstab_ge : ∀ t, t₁ ≤ t → FTStabilized (ss t) := fun t ht => by
      refine ⟨hterm_ge t ht, fun a ha c hc => ?_⟩
      have hts := ht_stab t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht)
      have ha_corr : a ∈ (ftFailurePattern hexec).Correct := (hts.2 a).mp ha
      have hc_cr : c ∈ (ftFailurePattern hexec).Crashed := (hts.1 c).mp hc
      exact ht_comp c hc_cr a ha_corr t
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)
    have halive_ne : (Finset.univ \ C).Nonempty := by
      obtain ⟨a, ha⟩ := hcorr
      exact ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha t₁⟩⟩
    by_cases hcard1 : (Finset.univ \ C).card = 1
    · obtain ⟨a, ha_mem⟩ := halive_ne
      have ha_alive : a ∉ (ss t₁).crashed := (Finset.mem_sdiff.mp ha_mem).2
      have huniq : ∀ b, b ∉ (ss t₁).crashed → b = a := fun b hb => by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
        have h1 : a = x := Finset.mem_singleton.mp (hx ▸ ha_mem)
        have h2 : b = x :=
          Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩)
        exact h2.trans h1.symm
      have hinv1 := ftReachable_baseInv (ftOmegaExecution_reachable hexec hinit t₁)
      have hnext := ftStabilized_sole_next_eq_self hinv1 (hstab_ge t₁ le_rfl) (hall_none t₁)
        ha_alive huniq
      obtain ⟨t', ht', hor⟩ := hfair.1 t₁ a (hall_none t₁) ha_alive hnext
        ((hterm_ge t₁ le_rfl).1 a ha_alive)
      rcases hor with hann' | hact_ss | hcr' | hact'
      · exact hno_ann ⟨t', hann'⟩
      · have htr := hexec t'
        rw [hact_ss] at htr
        obtain ⟨_, heq⟩ := ftTr_soleSurvivorAnnounce_iff.mp htr
        have : (ss (t' + 1)).announced = some a := by rw [← heq]; rfl
        exact hno_ann ⟨t' + 1, by simp [this]⟩
      · rw [hcr_const t' ht'] at hcr'; exact ha_alive hcr'
      · have hpass := (hterm_ge t' ht').1 a (by rw [hcr_const t' ht']; exact ha_alive)
        rw [hpass] at hact'; cases hact'
    · have hcard2 : 2 ≤ (Finset.univ \ C).card := by
        have hpos : 0 < (Finset.univ \ C).card := Finset.card_pos.mpr halive_ne; omega
      let M₀ := (Finset.univ \ C).sup (fun a => (ss t₁).nodeNext a)
      have hdrain_all : ∀ k : ℕ, FTDrainInv M₀ C (ss (t₁ + k)) := fun k => by
        induction k with
        | zero => simpa using ftDrainInv_init (hstab_ge t₁ le_rfl)
        | succ k ih =>
          have hinvk := ftReachable_baseInv (ftOmegaExecution_reachable hexec hinit (t₁ + k))
          rcases ftDrainInv_step_same_crashed hinvk ih (hall_none (t₁ + k)) (hexec (t₁ + k))
              (hcr_const (t₁ + k + 1) (by omega)) with hann' | ⟨hd', _, _⟩
          · exact absurd hann' (by simp [hall_none (t₁ + k + 1)])
          · exact hd'
      have hbud_mono : ∀ t t' : ℕ, t₁ ≤ t → t ≤ t' →
          ftTokenBudget M₀ (ss t') ≤ ftTokenBudget M₀ (ss t) := by
        intro t t' ht1 htt'
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htt'
        clear htt'
        induction d with
        | zero => exact le_rfl
        | succ d ih =>
          have hinv_d := ftReachable_baseInv (ftOmegaExecution_reachable hexec hinit (t + d))
          have hd_d : FTDrainInv M₀ C (ss (t + d)) := by
            have := hdrain_all (t + d - t₁)
            have heq : t₁ + (t + d - t₁) = t + d := by omega
            rwa [heq] at this
          rcases ftDrainInv_step_same_crashed hinv_d hd_d (hall_none (t + d)) (hexec (t + d))
              (hcr_const (t + d + 1) (by omega)) with hann' | ⟨_, _, hle⟩
          · exact absurd hann' (by simp [hall_none (t + d + 1)])
          · exact le_trans hle ih
      -- Strong induction on `b = ftTokenBudget M₀ (ss t)` derives `False`!
      have hcontra : ∀ (b : ℕ) (t : ℕ), t₁ ≤ t → ftTokenBudget M₀ (ss t) = b → False := by
        intro b
        induction b using Nat.strong_induction_on with
        | ind b ih =>
          intro t ht1 hbud
          have hinvt := ftReachable_baseInv (ftOmegaExecution_reachable hexec hinit t)
          have hcard2t : 2 ≤ (Finset.univ \ (ss t).crashed).card := by
            rw [hcr_const t ht1]; exact hcard2
          obtain ⟨p, tok, hp_alive, _, hmem_tok, hseq_eq⟩ :=
            ftStabilized_exists_current_token hinvt (hstab_ge t ht1) (hall_none t) hcard2t
          obtain ⟨t', ht', hor⟩ := hfair.2 t p tok (hall_none t) hp_alive hmem_tok
            ((hterm_ge t ht1).1 p hp_alive)
          -- Extract a tick `t'' ≥ t` at which `μs t'' = .recvToken p tok''`!
          have hex_rt : ∃ t'' : ℕ, t ≤ t'' ∧ ∃ tok'' : FTToken N, μs t'' = .recvToken p tok'' := by
            rcases hor with hann' | hrt | hdisc | hcr' | hact'
            · exact absurd hann' (by simp [hall_none t'])
            · exact ⟨t', ht', tok, hrt⟩
            · have htr' := hexec t'
              rw [hdisc] at htr'
              obtain ⟨⟨_, _, hseq_ne⟩, _⟩ := ftTr_discardToken_iff.mp htr'
              have hseq_diff : ((ss t).node p).seq ≠ ((ss t').node p).seq := fun heq =>
                hseq_ne (heq ▸ hseq_eq)
              -- Find first step in `[t, t')` where `((ss u).node p).seq` changes!
              have hstep_chg : ∀ d : ℕ, ((ss t).node p).seq ≠ ((ss (t + d)).node p).seq →
                  ∃ u : ℕ, t ≤ u ∧ u < t + d ∧
                    ((ss u).node p).seq ≠ ((ss (u + 1)).node p).seq := by
                intro d
                induction d with
                | zero => intro h; exact absurd rfl h
                | succ d ihd =>
                  intro hne
                  by_cases hprev : ((ss t).node p).seq = ((ss (t + d)).node p).seq
                  · exact ⟨t + d, by omega, by omega, hprev ▸ hne⟩
                  · obtain ⟨u, hu1, hu2, hchg⟩ := ihd hprev
                    exact ⟨u, hu1, by omega, hchg⟩
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht'
              obtain ⟨u, hu1, _, hchg⟩ := hstep_chg d hseq_diff
              have htr_u := hexec u
              cases ha_u : μs u with
              | internal _ =>
                rw [ha_u] at htr_u; obtain ⟨_, hEq⟩ := ftTr_internal_iff.mp htr_u
                exact absurd (by rw [hEq]) hchg
              | postAnnounceIdle =>
                rw [ha_u] at htr_u; obtain ⟨_, hEq⟩ := ftTr_postAnnounceIdle_iff.mp htr_u
                exact absurd (by rw [hEq]) hchg
              | becomePassive v =>
                rw [ha_u] at htr_u; obtain ⟨_, hEq⟩ := ftTr_becomePassive_iff.mp htr_u
                exfalso; apply hchg; rw [← hEq]
                by_cases hvp : p = v <;> simp [hvp]
              | sendBasic src dst =>
                rw [ha_u] at htr_u; obtain ⟨_, hEq⟩ := ftTr_sendBasic_iff.mp htr_u
                exfalso; apply hchg; rw [← hEq]
                by_cases hsp : p = src <;> simp [hsp]
              | recvBasic src dst mSeq =>
                rw [ha_u] at htr_u; obtain ⟨_, hEq⟩ := ftTr_recvBasic_iff.mp htr_u
                exact absurd (by rw [← hEq, FTState.recvBasicState_node_seq]) hchg
              | crash _ =>
                rw [ha_u] at htr_u; obtain ⟨_, hEq⟩ := ftTr_crash_iff.mp htr_u
                exact absurd (by rw [← hEq]; rfl) hchg
              | discardToken _ _ =>
                rw [ha_u] at htr_u; obtain ⟨_, hEq⟩ := ftTr_discardToken_iff.mp htr_u
                exact absurd (by rw [← hEq]; rfl) hchg
              | soleSurvivorAnnounce v =>
                rw [ha_u] at htr_u; obtain ⟨_, hEq⟩ := ftTr_soleSurvivorAnnounce_iff.mp htr_u
                exfalso; apply hchg; rw [← hEq]
                by_cases hvp : p = v <;> simp [hvp]
              | failureDetector v w =>
                rw [ha_u] at htr_u; obtain ⟨_, hEq⟩ := ftTr_failureDetector_iff.mp htr_u
                exact absurd (by rw [← hEq, FTState.failureDetectorState_node_seq]) hchg
              | recvToken v tok' =>
                rw [ha_u] at htr_u; obtain ⟨_, hEq⟩ := ftTr_recvToken_iff.mp htr_u
                by_cases hvp : v = p
                · subst hvp; exact ⟨u, hu1, tok', ha_u⟩
                · exact absurd
                    (by rw [← hEq, FTState.recvTokenState_node_ne _ v tok' (Ne.symm hvp)]) hchg
            · rw [hcr_const t' (le_trans ht1 ht'), ← hcr_const t ht1] at hcr'
              exact absurd hcr' hp_alive
            · have hpass := (hterm_ge t' (le_trans ht1 ht')).1 p
                (by rw [hcr_const t' (le_trans ht1 ht'), ← hcr_const t ht1]; exact hp_alive)
              rw [hpass] at hact'; cases hact'
          obtain ⟨t'', ht'', tok'', hrt''⟩ := hex_rt
          have ht1'' : t₁ ≤ t'' := le_trans ht1 ht''
          have htr'' := hexec t''
          rw [hrt''] at htr''
          obtain ⟨⟨hp_alive'', hmem'', hseq'', _, _⟩, heq''⟩ := ftTr_recvToken_iff.mp htr''
          have hinv'' := ftReachable_baseInv (ftOmegaExecution_reachable hexec hinit t'')
          have hd'' : FTDrainInv M₀ C (ss t'') := by
            have := hdrain_all (t'' - t₁)
            have heq : t₁ + (t'' - t₁) = t'' := by omega
            rwa [heq] at this
          rcases ftDrainInv_step_recvToken hinv'' hd'' hp_alive'' hmem'' hseq'' (hall_none t'')
              (heq''.symm ▸ htr'') with hann' | ⟨_, _, hdrop⟩
          · exact hno_ann ⟨t'' + 1, by rw [← heq'']; simp [hann']⟩
          · rw [heq''] at hdrop
            have hle_t := hbud_mono t t'' ht1 ht''
            have hlt_b : ftTokenBudget M₀ (ss (t'' + 1)) < b := by
              have := Nat.pos_of_ne_zero (NeZero.ne N); omega
            exact ih (ftTokenBudget M₀ (ss (t'' + 1))) hlt_b (t'' + 1) (by omega) rfl
      exact hcontra (ftTokenBudget M₀ (ss t₁)) t₁ le_rfl rfl
  -- Extract first announcement tick `t*` (giving alive announcer!) AND a tick `≥ t₀`!
  let tStar := Nat.find hex_ann
  have htStar_ann : (ss tStar).announced.isSome := Nat.find_spec hex_ann
  obtain ⟨i, hi_ann⟩ := Option.isSome_iff_exists.mp htStar_ann
  have htStar_pos : 0 < tStar := by
    by_contra h0
    have hz : tStar = 0 := by omega
    rw [hz, hinit] at hi_ann
    simp at hi_ann
  have hprev_none : (ss (tStar - 1)).announced = none := by
    have hnot := Nat.find_min hex_ann (show tStar - 1 < tStar by omega)
    exact Option.eq_none_iff_forall_ne_some.mpr fun j hj => hnot (by simp [hj])
  have htr_star : (ftLTS N).Tr (ss (tStar - 1)) (μs (tStar - 1)) (ss tStar) := by
    have h := hexec (tStar - 1)
    have hadd : tStar - 1 + 1 = tStar := by omega
    rwa [hadd] at h
  have ⟨hi_alive, _⟩ := ft_safety_at_announce
    (ftOmegaExecution_reachable hexec hinit (tStar - 1)) htr_star hprev_none hi_ann
  obtain ⟨t₀, ht₀⟩ := hterm
  have hann_mono : ∀ k : ℕ, (ss (tStar + k)).announced = some i := fun k => by
    induction k with
    | zero => simpa using hi_ann
    | succ k ih => exact ftTr_announced_of_some (hexec (tStar + k)) ih
  have hge_ann : (ss (max t₀ tStar)).announced.isSome := by
    have heq : max t₀ tStar = tStar + (max t₀ tStar - tStar) := by omega
    rw [heq, hann_mono]
    rfl
  exact ⟨⟨tStar, i, hi_alive, hi_ann⟩, ⟨max t₀ tStar, ⟨t₀, le_max_left _ _, ht₀⟩, hge_ann⟩⟩

/-- **Theorem 2 (`main.tex:519-521`)**: The fault-tolerant version of Safra's algorithm
(Algorithms 5–10) is a correct termination detection algorithm over a crash-prone asynchronous
ring with a Perfect Failure Detector:
1. **Safety**: every announced reachable configuration is genuinely terminated (`ft_safety`), and
   at the announcement transition the announcer is alive (`ft_safety_at_announce`).
2. **Strong Accuracy**: every infinite execution from `ftInitState initActive` automatically
   satisfies Chandra–Toueg `StrongAccuracy` (`ft_strongAccuracy`).
3. **Liveness (infinite executions with `IsPerfect`)**: in every fair infinite execution with a
   Perfect Failure Detector and at least one correct node, termination leads to an announcement
   by an alive node (`ft_liveness_omega`).
4. **Liveness (finite bounded drain)**: once terminated and crashes are detected by alive nodes,
   announcement is reachable without further crashes in at most `3 * N + 1` steps
   (`ft_liveness_bounded`). -/
theorem fault_tolerant_safra_correct [NeZero N] (initActive : Fin N → Bool) :
    (∀ s : FTState N, FTReachable initActive s → s.announced.isSome → s.Terminated) ∧
    (∀ s s' : FTState N, ∀ a : FTAction N, ∀ i : Fin N,
      FTReachable initActive s → (ftLTS N).Tr s a s' →
      s.announced = none → s'.announced = some i → i ∉ s'.crashed ∧ s'.Terminated) ∧
    (∀ (ss : ωSequence (FTState N)) (μs : ωSequence (FTAction N))
      (hexec : (ftLTS N).OmegaExecution ss μs),
      ss 0 = ftInitState initActive →
      StrongAccuracy (ftFailurePattern hexec) (ftDetectorHistory ss)) ∧
    (∀ (ss : ωSequence (FTState N)) (μs : ωSequence (FTAction N))
      (hexec : (ftLTS N).OmegaExecution ss μs),
      ss 0 = ftInitState initActive →
      IsPerfect (ftFailurePattern hexec) (ftDetectorHistory ss) →
      (ftFailurePattern hexec).Correct.Nonempty →
      FTFair ss μs →
      (∃ t₀ : ℕ, (ss t₀).Terminated) →
      ∃ t : ℕ, ∃ i : Fin N, i ∉ (ss t).crashed ∧ (ss t).announced = some i) ∧
    (∀ s : FTState N, FTReachable initActive s → FTStabilized s →
      (Finset.univ \ s.crashed).Nonempty →
      ∃ tr : List (FTAction N), ∃ s' : FTState N,
        (ftLTS N).MTr s tr s' ∧ tr.length ≤ 3 * N + 1 ∧
        s'.crashed = s.crashed ∧ s'.announced.isSome) :=
  ⟨fun _ hr hann => ft_safety hr hann,
   fun _ _ _ _ hr htr hpre hpost => ft_safety_at_announce hr htr hpre hpost,
   fun _ _ hexec hinit => ft_strongAccuracy hexec hinit,
   fun _ _ hexec hinit hperf hcorr hfair hterm =>
     (ft_liveness_omega hexec hinit hperf hcorr hfair hterm).1,
   fun _ hr hstab halive => ft_liveness_bounded hr hstab halive⟩

/-! ### Non-Vacuity Witness for Theorem 2 (`fault_tolerant_safra_nonvacuity`) -/

private def ex2StateAt (t : ℕ) : FTState 3 :=
  (ftRunTrace? (ftInitState (fun _ => true)) (example2Trace.take t)).getD
    (ftInitState (fun _ => true))

private def ex2ActionAt (t : ℕ) : FTAction 3 :=
  example2Trace.getD t .postAnnounceIdle

private def ex2States : ωSequence (FTState 3) := ⟨ex2StateAt⟩

private def ex2Actions : ωSequence (FTAction 3) := ⟨ex2ActionAt⟩

private theorem ex2StateAt_eq_of_ge {t : ℕ} (ht : 20 ≤ t) : ex2StateAt t = ex2StateAt 20 := by
  have hlen : example2Trace.length = 20 := rfl
  simp [ex2StateAt, List.take_of_length_le (by omega : example2Trace.length ≤ t),
    List.take_of_length_le (by omega : example2Trace.length ≤ 20)]

private theorem ftRunTrace?_step_take [NeZero N] (d0 : FTState N) :
    ∀ (s0 : FTState N) (tr : List (FTAction N)) (sf : FTState N),
      ftRunTrace? s0 tr = some sf →
      ∀ (k : ℕ), k < tr.length →
        ftStep? ((ftRunTrace? s0 (tr.take k)).getD d0) (tr.getD k .postAnnounceIdle) =
          some ((ftRunTrace? s0 (tr.take (k + 1))).getD d0)
  | _, [], _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | s0, a :: rest, sf, hrun, 0, _ => by
    simp only [ftRunTrace?_cons] at hrun
    cases hstep : ftStep? s0 a with
    | none => simp [hstep] at hrun
    | some s1 => simp [hstep]
  | s0, a :: rest, sf, hrun, k + 1, hk => by
    simp only [ftRunTrace?_cons] at hrun
    cases hstep : ftStep? s0 a with
    | none => simp [hstep] at hrun
    | some s1 =>
      simp only [hstep, Option.bind_some] at hrun
      have ih := ftRunTrace?_step_take d0 s1 rest sf hrun k (by simpa using hk)
      simpa [hstep] using ih

private theorem ex2_omega_step : (ftLTS 3).OmegaExecution ex2States ex2Actions := by
  intro t
  change ftStep? (ex2StateAt t) (ex2ActionAt t) = some (ex2StateAt (t + 1))
  have hlen : example2Trace.length = 20 := rfl
  by_cases hlt : t < 20
  · obtain ⟨sf, hrun⟩ : ∃ sf, ftRunTrace? (ftInitState (fun _ => true)) example2Trace = some sf :=
      Option.isSome_iff_exists.mp (by decide)
    exact ftRunTrace?_step_take (ftInitState (fun _ => true)) (ftInitState (fun _ => true))
      example2Trace sf hrun t (by omega)
  · have hge : 20 ≤ t := Nat.le_of_not_lt hlt
    have hact : ex2ActionAt t = .postAnnounceIdle := by
      simp [ex2ActionAt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega : example2Trace.length ≤ t)]
    rw [ex2StateAt_eq_of_ge hge, ex2StateAt_eq_of_ge (t := t + 1) (by omega), hact]
    exact ftTr_postAnnounceIdle_iff.mpr ⟨by decide, rfl⟩

/-- Joint non-vacuity witness for **Theorem 2** (`fault_tolerant_safra_correct` and
`ft_liveness_omega`): on a non-degenerate faulty 3-node ring (extending Example 2 with
`postAnnounceIdle`), all hypotheses of `ft_liveness_omega` (`OmegaExecution`, `IsPerfect`,
`Correct.Nonempty`, `FTFair`, `Terminated`) hold simultaneously, with a genuine crash
(`0 ∈ Crashed`), two correct nodes (`1, 2 ∈ Correct`), and an initially active configuration. -/
theorem fault_tolerant_safra_nonvacuity :
    ∃ (ss : ωSequence (FTState 3)) (μs : ωSequence (FTAction 3))
      (hexec : (ftLTS 3).OmegaExecution ss μs),
      ss 0 = ftInitState (fun _ => true) ∧
      ¬ (ss 0).Terminated ∧
      (0 : Fin 3) ∈ (ftFailurePattern hexec).Crashed ∧
      (1 : Fin 3) ∈ (ftFailurePattern hexec).Correct ∧
      (2 : Fin 3) ∈ (ftFailurePattern hexec).Correct ∧
      IsPerfect (ftFailurePattern hexec) (ftDetectorHistory ss) ∧
      (ftFailurePattern hexec).Correct.Nonempty ∧
      FTFair ss μs ∧
      (∃ t₀ : ℕ, (ss t₀).Terminated) ∧
      (∃ t : ℕ, ∃ i : Fin 3, i ∉ (ss t).crashed ∧ (ss t).announced = some i) := by
  refine ⟨ex2States, ex2Actions, ex2_omega_step, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · intro hterm
    have hact : ((ex2StateAt 0).node 0).active = true := by decide
    have hnot : (0 : Fin 3) ∉ (ex2StateAt 0).crashed := by decide
    have hpass : ((ex2StateAt 0).node 0).active = false := hterm.1 0 hnot
    rw [hact] at hpass; cases hpass
  · refine ⟨20, ?_⟩; decide
  · intro t
    change (1 : Fin 3) ∉ (ex2StateAt t).crashed
    by_cases hlt : t < 20
    · have hfin : ∀ k : Fin 20, (1 : Fin 3) ∉ (ex2StateAt k.val).crashed := by decide
      exact hfin ⟨t, hlt⟩
    · rw [ex2StateAt_eq_of_ge (Nat.le_of_not_lt hlt)]; decide
  · intro t
    change (2 : Fin 3) ∉ (ex2StateAt t).crashed
    by_cases hlt : t < 20
    · have hfin : ∀ k : Fin 20, (2 : Fin 3) ∉ (ex2StateAt k.val).crashed := by decide
      exact hfin ⟨t, hlt⟩
    · rw [ex2StateAt_eq_of_ge (Nat.le_of_not_lt hlt)]; decide
  · refine ⟨⟨20, fun p hp q hq t' ht' => ?_⟩,
      ft_strongAccuracy (initActive := fun _ => true) ex2_omega_step rfl⟩
    have hp0 : p = 0 := by
      obtain ⟨tc, htc⟩ := hp
      have hsub : (ex2StateAt tc).crashed ⊆ (ex2StateAt 20).crashed := by
        by_cases hlt : tc < 20
        · have hfin : ∀ k : Fin 20, (ex2StateAt k.val).crashed ⊆ (ex2StateAt 20).crashed := by
            decide
          exact hfin ⟨tc, hlt⟩
        · rw [ex2StateAt_eq_of_ge (Nat.le_of_not_lt hlt)]
      have hp20 : p ∈ (ex2StateAt 20).crashed := hsub htc
      have hcr20 : (ex2StateAt 20).crashed = {0} := by decide
      rw [hcr20, Finset.mem_singleton] at hp20
      exact hp20
    have hq_ne0 : q ≠ 0 := by
      intro heq; subst heq; exact hq 20 (by decide)
    subst hp0
    change (0 : Fin 3) ∈ ((ex2StateAt t').node q).knownCrashed ∪ ((ex2StateAt t').node q).report
    rw [ex2StateAt_eq_of_ge ht']
    match q with
    | ⟨0, _⟩ => exact absurd rfl hq_ne0
    | ⟨1, _⟩ =>
      have h1 : (0 : Fin 3) ∈
          ((ex2StateAt 20).node 1).knownCrashed ∪ ((ex2StateAt 20).node 1).report := by decide
      exact h1
    | ⟨2, _⟩ =>
      have h2 : (0 : Fin 3) ∈
          ((ex2StateAt 20).node 2).knownCrashed ∪ ((ex2StateAt 20).node 2).report := by decide
      exact h2
  · refine ⟨2, fun t => ?_⟩
    change (2 : Fin 3) ∉ (ex2StateAt t).crashed
    by_cases hlt : t < 20
    · have hfin : ∀ k : Fin 20, (2 : Fin 3) ∉ (ex2StateAt k.val).crashed := by decide
      exact hfin ⟨t, hlt⟩
    · rw [ex2StateAt_eq_of_ge (Nat.le_of_not_lt hlt)]; decide
  · refine ⟨fun t _ _ _ _ _ => ⟨max t 20, le_max_left _ _, Or.inl ?_⟩,
            fun t _ _ _ _ _ _ => ⟨max t 20, le_max_left _ _, Or.inl ?_⟩⟩
    · change (ex2StateAt (max t 20)).announced.isSome
      rw [ex2StateAt_eq_of_ge (le_max_right _ _)]; decide
    · change (ex2StateAt (max t 20)).announced.isSome
      rw [ex2StateAt_eq_of_ge (le_max_right _ _)]; decide
  · refine ⟨20, ?_⟩
    change (ex2StateAt 20).Terminated
    have hdec : decide (ex2StateAt 20).Terminated = true := by decide
    exact of_decide_eq_true hdec
  · exact ⟨20, 2, by decide, by decide⟩

end FTMainTheorems

end Papers.arxiv_2602_00272
