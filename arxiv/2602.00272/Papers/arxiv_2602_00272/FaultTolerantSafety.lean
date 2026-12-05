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

public import Papers.arxiv_2602_00272.FaultTolerantSafetyInv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Filter

/-!
# Safety Proof for the Fault-Tolerant Version of Safra's Algorithm (Theorem 2, Safety)

This module completes the **Safety** half of **Theorem 2** (`main.tex:519-534`) in Wan Fokkink,
Georgios Karlos, and Andy S. Tatman, *A Fault-Tolerant Version of Safra's Termination Detection
Algorithm* (`arXiv:2602.00272`), establishing preservation of `FTFullInv` across token reception
(`Algorithm 8`, `main.tex:374-417`) and assembling the full reachability invariant and safety
theorems.

## Main results

* `Papers.arxiv_2602_00272.ftFullInv_trInv`: `FTFullInv` is preserved by every transition of
  `ftLTS N`.
* `Papers.arxiv_2602_00272.ftReachable_fullInv`: every reachable configuration of `ftLTS N`
  satisfies `FTFullInv`.
* `Papers.arxiv_2602_00272.ft_safety`: whenever termination is announced in a reachable state,
  the system is genuinely terminated (`s.Terminated`).
* `Papers.arxiv_2602_00272.ft_safety_at_announce`: whenever an unannounced reachable state
  transitions to an announced state `s'`, the announcer is alive and `s'.Terminated` holds.
-/

public section

namespace Papers.arxiv_2602_00272

open Cslib

section FTSafetyMain

variable {N : ℕ}

private theorem ftFullInv_step_recvToken [NeZero N] {s : FTState N} (hfull : FTFullInv s)
    {i : Fin N} {tok : FTToken N} (hi_alive : i ∉ s.crashed) (hmem_tok : (i, tok) ∈ s.tokens)
    (hseq_eq : tok.seq = (s.node i).seq + 1) (hpass : (s.node i).active = false)
    (hann_none : s.announced = none)
    (htr : (ftLTS N).Tr s (.recvToken i tok) (s.recvTokenState i tok)) :
    FTFullInv (s.recvTokenState i tok) := by
  have hbase' := ftBaseInv_trInv _ _ _ htr hfull.base
  have htok_prog_i : FTState.tokProg i tok = s.nodeNext i :=
    (ftTokProg_eq_nodeNext_iff (hfull.base.tok_progress_le (i, tok) hmem_tok).1).mpr hseq_eq
  have hcur_i : s.IsCurrentTok i tok := ⟨hi_alive, htok_prog_i⟩
  have hi_min : ∀ a : Fin N, a ∉ s.crashed → s.nodeNext i ≤ s.nodeNext a := fun a ha =>
    htok_prog_i ▸ (hfull.base.tok_progress_le (i, tok) hmem_tok).2 a ha
  obtain ⟨harc1, harc2, harc3⟩ := hfull.activeTok_arc hann_none (i, tok) hmem_tok hcur_i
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
  have hci1_eq : ci1 = nd.knownCrashed ∪ tok.crashed := by
    ext x; simp only [ci1, ct1, Finset.mem_union, Finset.mem_sdiff]
    by_cases h : x ∈ nd.knownCrashed <;> simp [h]
  have hci1_sub : ci1 ∪ rep1 ⊆ s.crashed := by
    intro x hx
    simp only [Finset.mem_union, hci1_eq, rep1, Finset.mem_sdiff] at hx
    rcases hx with (hkc | htc) | ⟨hrp, _⟩
    · exact hfull.base.known_sub_crashed i (Finset.mem_union_left _ hkc)
    · exact hfull.base.tok_crashed_sub (i, tok) hmem_tok htc
    · exact hfull.base.known_sub_crashed i (Finset.mem_union_right _ hrp)
  have hself1 : i ∉ ci1 ∪ rep1 := fun h => hi_alive (hci1_sub h)
  have hsub_old_union : nd.knownCrashed ∪ nd.report ⊆ ci1 ∪ rep1 := by
    intro x hx
    simp only [ci1, ct1, rep1, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
    rcases hx with hkc | hrp
    · exact Or.inl (Or.inl hkc)
    · by_cases hct : x ∈ tok.crashed ∧ x ∉ nd.knownCrashed
      · exact Or.inl (Or.inr hct)
      · exact Or.inr ⟨hrp, hct⟩
  by_cases hann_cond : blk1 = i ∧ sumI = 0
  · let s1 : FTState N :=
      { s with
        node := Function.update s.node i
          { nd with black := blk1, knownCrashed := ci1, report := rep1 }
        tokens := s.tokens.erase (i, tok)
        announced := some i }
    have hrt_eq : s.recvTokenState i tok = s1 :=
      FTState.recvTokenState_of_announce1 s i tok hann_cond
    rw [hrt_eq]
    have hbase1 : FTBaseInv s1 := hrt_eq ▸ hbase'
    have hblk_nd : nd.black = i := by
      have hd0 : ringDist i blk1 = 0 := by rw [hann_cond.1, ringDist_self]
      have hmax : max (ringDist i nd.black) (ringDist i tok.black) = 0 := by
        simpa [blk1, ringDist_furthest] using hd0
      exact (ringDist_eq_zero_iff i nd.black).mp (by omega)
    have hblk_tok : tok.black = i := by
      have hd0 : ringDist i blk1 = 0 := by rw [hann_cond.1, ringDist_self]
      have hmax : max (ringDist i nd.black) (ringDist i tok.black) = 0 := by
        simpa [blk1, ringDist_furthest] using hd0
      exact (ringDist_eq_zero_iff i tok.black).mp (by omega)
    have htok_hor : FTState.tokHorizon i tok = s.nodeNext i := by
      rw [FTState.tokHorizon_eq_add_ringDist, htok_prog_i, hblk_tok, ringDist_self, add_zero]
    have hnd_hor : s.nodeHorizon i = s.nodeNext i := by
      rw [FTState.nodeHorizon_eq_add_ringDist,
        show (s.node i).black = i from hblk_nd, ringDist_self, add_zero]
    have hcv : FTCutValid s i tok ci1 (s.nodeNext i) := by
      refine ⟨by rw [hci1_eq]; exact Finset.subset_union_right,
        Finset.subset_union_left.trans hci1_sub, le_of_eq htok_hor,
        fun j hj => harc2 j (by rwa [← hci1_eq]), ?_, ?_⟩
      · intro j hj hle
        have hge : s.nodeNext i ≤ s.nodeNext j := htok_prog_i ▸ harc2 j (by rwa [← hci1_eq])
        have hji : j = i := ftNodeNext_injective_mod (le_antisymm hle hge)
        subst hji
        exact ⟨by rw [hci1_eq]; exact Finset.subset_union_left, le_of_eq hnd_hor⟩
      · intro j hj hlt
        apply Finset.Subset.antisymm
        · intro x hx
          rw [hci1_eq, Finset.mem_union]
          by_cases hxi : x ∈ nd.knownCrashed
          · exact Or.inl hxi
          · exact Or.inr (harc1 x j (by rwa [← hci1_eq]) hx hxi)
        · intro x hx
          rw [hci1_eq, Finset.mem_union] at hx
          rcases hx with hxi | hxt
          · have hi_not_j : i ∉ (s.node j).knownCrashed := fun h =>
              hi_alive (hfull.base.known_sub_crashed j (Finset.mem_union_left _ h))
            exact hfull.knownCrashed_mono hann_none x j i hlt hi_not_j hxi
          · by_contra hx_not_j
            have hle := harc3 x j hxt hx_not_j (by rwa [← hci1_eq])
            rw [htok_hor] at hle; omega
    have hcutSum_zero : s.cutSum tok ci1 (s.nodeNext i) = 0 := by
      let U := Finset.univ \ ci1
      have hiU : i ∈ U :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun h => hself1 (Finset.mem_union_left _ h)⟩
      have hf1 : U.filter (fun j => s.nodeNext i < s.nodeNext j) = U.erase i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, U, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨hj, hlt⟩; exact ⟨fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt, hj⟩
        · rintro ⟨hne, hj⟩
          have hge := htok_prog_i ▸ harc2 j (by rwa [← hci1_eq])
          exact ⟨hj, lt_of_le_of_ne hge fun h => hne (ftNodeNext_injective_mod h.symm)⟩
      have hf2 : U.filter (fun j => s.nodeNext j ≤ s.nodeNext i) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_singleton, U, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hj, hle⟩
          have hge := htok_prog_i ▸ harc2 j (by rwa [← hci1_eq])
          exact ftNodeNext_injective_mod (le_antisymm hle hge)
        · rintro rfl; exact ⟨fun h => hself1 (Finset.mem_union_left _ h), le_rfl⟩
      have htc_eq : tokCount1 = Function.update tok.count i (∑ u ∈ U, nd.count u) := by
        simp [tokCount1, hann_cond.1, U]
      rw [FTState.cutSum_eq_sum_add_sum]
      change (∑ j ∈ U.filter (fun j => s.nodeNext i < s.nodeNext j), tok.count j) +
        (∑ j ∈ U.filter (fun j => s.nodeNext j ≤ s.nodeNext i), ∑ u ∈ U, (s.node j).count u) = 0
      rw [hf1, hf2, Finset.sum_singleton]
      have hsumI : ∑ j ∈ U, tokCount1 j = 0 := hann_cond.2
      rw [← Finset.add_sum_erase _ _ hiU, htc_eq, Function.update_self] at hsumI
      have hrest : ∑ j ∈ U.erase i, Function.update tok.count i (∑ u ∈ U, nd.count u) j =
          ∑ j ∈ U.erase i, tok.count j :=
        Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [hrest] at hsumI
      dsimp only [nd] at hsumI; omega
    obtain ⟨hphi, hpsi⟩ :=
      hfull.activeTok_good hann_none (i, tok) hmem_tok hcur_i ci1 (s.nodeNext i) hcv
    rw [FTState.cutExcess_eq_cutSum_sub, hcutSum_zero] at hphi hpsi
    have hcard_le0 : (s.basicMsgs.filter fun m =>
        m.src ∉ ci1 ∧ m.dst ∉ ci1 ∧ m.sendProgress ≤ s.nodeNext i).card = 0 := by omega
    have hterm1 : s1.Terminated := by
      refine ⟨fun a ha => ?_, fun m hm => ?_⟩
      · by_cases hai : a = i
        · subst hai; simpa [s1, nd] using hpass
        · have ha_notC : a ∉ ci1 := fun h => ha (hci1_sub (Finset.mem_union_left _ h))
          have hlt : s.nodeNext i < s.nodeNext a :=
            lt_of_le_of_ne (hi_min a ha) fun h => hai (ftNodeNext_injective_mod h.symm)
          by_contra hact
          have hact_t : (s.node a).active = true := by
            simp only [s1, Function.update_of_ne hai] at hact
            exact Bool.eq_true_of_not_eq_false hact
          have h1 := hpsi (Or.inl ⟨a, ha_notC, hlt, hact_t⟩)
          omega
      · by_cases hdst_cr : m.dst ∈ s.crashed
        · exact Or.inl hdst_cr
        · refine Or.inr ?_
          have hdst_notC : m.dst ∉ ci1 := fun h => hdst_cr (hci1_sub (Finset.mem_union_left _ h))
          have hsrc_inC : m.src ∈ ci1 := by
            by_contra hsrc_notC
            by_cases hle : m.sendProgress ≤ s.nodeNext i
            · have hpos : 0 < (s.basicMsgs.filter fun m =>
                  m.src ∉ ci1 ∧ m.dst ∉ ci1 ∧ m.sendProgress ≤ s.nodeNext i).card :=
                Multiset.card_pos_iff_exists_mem.mpr
                  ⟨m, Multiset.mem_filter.mpr ⟨hm, hsrc_notC, hdst_notC, hle⟩⟩
              omega
            · have h1 := hpsi (Or.inr ⟨m, hm, hsrc_notC, hdst_notC, Nat.lt_of_not_le hle⟩)
              omega
          by_cases hmd : m.dst = i
          · rw [hmd]; simp [s1, hsrc_inC]
          · have hlt : s.nodeNext i < s.nodeNext m.dst :=
              lt_of_le_of_ne (hi_min m.dst hdst_cr) fun h => hmd (ftNodeNext_injective_mod h.symm)
            simpa [s1, hmd, hcv.2.2.2.2.2 m.dst hdst_notC hlt] using hsrc_inC
    change FTFullInv s1
    exact
      { base := hbase1
        announced_terminated := fun _ => hterm1
        knownCrashed_mono := fun ha => by simp [s1] at ha
        lastTok_prop := fun ha => by simp [s1] at ha
        activeTok_arc := fun ha => by simp [s1] at ha
        activeTok_good := fun ha => by simp [s1] at ha }
  · by_cases hns_self : needNS = true ∧ nxt1 = i
    · have hneed : nd.next ∈ ct1 := of_decide_eq_true hns_self.1
      have hspec := nextAliveFrom_spec (i := i) (start := nd.next) (skip := ci1 ∪ rep1)
        hself1 (fun x hx => hsub_old_union (hfull.base.next_between_mem i x hx))
        (Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ hneed)))
      have hnxt_eq_i : nextAliveFrom nd.next (ci1 ∪ rep1) = i := by
        have := hns_self.2; simp only [nxt1, hns_self.1, ↓reduceIte] at this; exact this
      have hall_other : ∀ x : Fin N, x ≠ i → x ∈ ci1 ∪ rep1 := hspec.2.2.1 hnxt_eq_i
      let s1 : FTState N :=
        { s with
          node := Function.update s.node i
            { nd with black := blk1, next := i, knownCrashed := ci1 ∪ rep1, report := ∅ }
          tokens := s.tokens.erase (i, tok)
          announced := some i }
      have hrt_eq : s.recvTokenState i tok = s1 :=
        FTState.recvTokenState_of_announce2 s i tok hann_cond hns_self
      rw [hrt_eq]
      have hbase1 : FTBaseInv s1 := hrt_eq ▸ hbase'
      have hterm2 : s1.Terminated := by
        refine ⟨fun a ha => ?_, fun m hm => ?_⟩
        · have hai : a = i := by
            by_contra hne; exact ha (hci1_sub (hall_other a hne))
          subst hai; simpa [s1, nd] using hpass
        · by_cases hdst_cr : m.dst ∈ s.crashed
          · exact Or.inl hdst_cr
          · have hdi : m.dst = i := by
              by_contra hne; exact hdst_cr (hci1_sub (hall_other m.dst hne))
            have hne : m.src ≠ i := hdi ▸ (hfull.base.basicMsg_ok m hm).1
            exact Or.inr (by rw [hdi]; simp [s1, hall_other m.src hne])
      change FTFullInv s1
      exact
        { base := hbase1
          announced_terminated := fun _ => hterm2
          knownCrashed_mono := fun ha => by simp [s1] at ha
          lastTok_prop := fun ha => by simp [s1] at ha
          activeTok_arc := fun ha => by simp [s1] at ha
          activeTok_good := fun ha => by simp [s1] at ha }
    · let s1 : FTState N :=
        { s with
          node := Function.update s.node i
            { nd with
              black := i, seq := nd.seq + 1, next := nxt1,
              knownCrashed := ci2, report := rep2, lastTok := newTok }
          tokens := (nxt1, newTok) ::ₘ (s.tokens.erase (i, tok)) }
      have hrt_eq : s.recvTokenState i tok = s1 :=
        FTState.recvTokenState_of_forward s i tok hann_cond hns_self
      rw [hrt_eq]
      have hbase1 : FTBaseInv s1 := hrt_eq ▸ hbase'
      have hnn_i : s1.nodeNext i = s.nodeNext i + N := by
        rw [FTState.nodeNext_eq_seq_mul_add, FTState.nodeNext_eq_seq_mul_add]
        simp only [s1, Function.update_self, Nat.add_mul, Nat.one_mul]
        dsimp only [nd]; omega
      have hnn_ne : ∀ u, u ≠ i → s1.nodeNext u = s.nodeNext u := fun u hu => by
        rw [FTState.nodeNext_eq_seq_mul_add, FTState.nodeNext_eq_seq_mul_add]
        simp [s1, hu]
      have hnewTok_prog : FTState.tokProg nxt1 newTok = s.nodeNext i + ringDist i nxt1 := by
        unfold newTok; split_ifs <;> exact ftTokProg_forward s i nxt1 tok hseq_eq _ _ _
      have hunion2 : ci2 ∪ rep2 = ci1 ∪ rep1 := by unfold ci2 rep2; split_ifs <;> simp
      have hci1_sub_ci2 : ci1 ⊆ ci2 := by
        unfold ci2
        split_ifs
        · exact Finset.subset_union_left
        · exact Finset.Subset.rfl
      have hci2_eq : ci2 = nd.knownCrashed ∪ newTok.crashed := by
        ext x
        by_cases hrep : rep1 = ∅
        · simp only [ci2, newTok, hrep, ne_eq, not_true_eq_false, ↓reduceIte, ci1, ct1,
            Finset.mem_union, Finset.mem_sdiff]
        · simp only [ci2, newTok, hrep, ne_eq, not_false_eq_true, ↓reduceIte, ci1, ct1,
            Finset.mem_union, Finset.mem_sdiff]
          by_cases h : x ∈ nd.knownCrashed <;> simp [h]
      have hnxt1_bet : ∀ x, RingBetween i nxt1 x → x ∈ ci1 ∪ rep1 := by
        have := hbase1.next_between_mem i
        simp only [s1, Function.update_self, hunion2] at this
        exact this
      have hno_old_cur : ∀ p ∈ s.tokens.erase (i, tok), ¬ s1.IsCurrentTok p.1 p.2 := by
        intro p hp hcur
        rw [FTState.isCurrentTok_iff] at hcur
        have hle := (hfull.base.tok_progress_le p (Multiset.mem_of_mem_erase hp)).2 i hi_alive
        by_cases hpi : p.1 = i
        · rw [hpi] at hle; rw [hpi, hnn_i] at hcur; have := Nat.pos_of_ne_zero (NeZero.ne N); omega
        · rw [hnn_ne p.1 hpi] at hcur
          have hlt : s.nodeNext i < s.nodeNext p.1 :=
            lt_of_le_of_ne (hi_min p.1 hcur.1) fun h => hpi (ftNodeNext_injective_mod h.symm)
          omega
      have hcur_nxt1_ne : s1.IsCurrentTok nxt1 newTok → nxt1 ≠ i := by
        intro hcur heq
        rw [FTState.isCurrentTok_iff] at hcur
        have hprog := hnewTok_prog
        rw [heq, ringDist_self, add_zero] at hprog
        rw [heq, hnn_i] at hcur
        have := Nat.pos_of_ne_zero (NeZero.ne N); omega
      have hnd_sub_nxt : s1.IsCurrentTok nxt1 newTok →
          nd.knownCrashed ⊆ (s.node nxt1).knownCrashed := by
        intro hcur x hx
        have hne := hcur_nxt1_ne hcur
        have hlt : s.nodeNext i < s.nodeNext nxt1 :=
          lt_of_le_of_ne (hi_min nxt1 hcur.1) fun h => hne (ftNodeNext_injective_mod h.symm)
        have hi_not_nxt : i ∉ (s.node nxt1).knownCrashed := fun h =>
          hi_alive (hfull.base.known_sub_crashed nxt1 (Finset.mem_union_left _ h))
        exact hfull.knownCrashed_mono hann_none x nxt1 i hlt hi_not_nxt hx
      have hunion_sub_nxt : s1.IsCurrentTok nxt1 newTok →
          ci1 ∪ rep1 ⊆ (s.node nxt1).knownCrashed ∪ newTok.crashed := by
        intro hcur x hx
        have hsub := hnd_sub_nxt hcur
        by_cases hrep : rep1 = ∅
        · rw [hrep, Finset.union_empty, hci1_eq] at hx
          have hnt : newTok.crashed = ct1 := by simp [newTok, hrep]
          rw [hnt]
          rcases Finset.mem_union.mp hx with h1 | h2
          · exact Finset.mem_union_left _ (hsub h1)
          · by_cases h1 : x ∈ nd.knownCrashed
            · exact Finset.mem_union_left _ (hsub h1)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h2, h1⟩)
        · have hnt : newTok.crashed = ct1 ∪ rep1 := by simp [newTok, hrep]
          rw [hnt]
          simp only [ci1, Finset.mem_union] at hx ⊢
          rcases hx with (h1 | h2) | h3
          · exact Or.inl (hsub h1)
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
      have hhor_rep_ne : nxt1 ≠ i → rep1 ≠ ∅ →
          FTState.tokHorizon nxt1 newTok = s.nodeNext i + N := fun hne hrep => by
        rw [FTState.tokHorizon_eq_add_ringDist, hnewTok_prog]
        have hblk : newTok.black = i := by simp [newTok, hrep]
        rw [hblk]
        have hsymm := ringDist_add_symm hne.symm
        omega
      have hhor_ge_old : nxt1 ≠ i →
          s.nodeHorizon i ≤ FTState.tokHorizon nxt1 newTok ∧
            FTState.tokHorizon i tok ≤ FTState.tokHorizon nxt1 newTok := by
        intro hne
        by_cases hrep : rep1 = ∅
        · have hblk_eq : newTok.black = furthest i blk2 nxt1 := by simp [newTok, hrep]
          have hd_nxt : ringDist i nxt1 ≤ ringDist i newTok.black := by
            rw [hblk_eq, ringDist_furthest]; exact le_max_right _ _
          have hd_blk1 : ringDist i blk1 ≤ ringDist i newTok.black := by
            rw [hblk_eq, ringDist_furthest i blk2 nxt1]
            have hblk2_ge : ringDist i blk1 ≤ ringDist i blk2 := by
              unfold blk2
              split_ifs
              · rw [ringDist_furthest i blk1 nxt1]; exact le_max_left _ _
              · exact le_rfl
            exact le_trans hblk2_ge (le_max_left _ _)
          have hhor_eq : FTState.tokHorizon nxt1 newTok =
              s.nodeNext i + ringDist i newTok.black := by
            rw [FTState.tokHorizon_eq_add_ringDist, hnewTok_prog]
            have hadd := ringDist_add_of_le hd_nxt
            omega
          have hd_nd : ringDist i nd.black ≤ ringDist i blk1 := by
            unfold blk1; rw [ringDist_furthest]; exact le_max_left _ _
          have hd_tok : ringDist i tok.black ≤ ringDist i blk1 := by
            unfold blk1; rw [ringDist_furthest]; exact le_max_right _ _
          rw [hhor_eq, FTState.nodeHorizon_eq_add_ringDist, FTState.tokHorizon_eq_add_ringDist,
            htok_prog_i]
          exact ⟨by dsimp only [nd] at hd_nd; omega, by omega⟩
        · rw [hhor_rep_ne hne hrep, FTState.nodeHorizon_eq_add_ringDist,
            FTState.tokHorizon_eq_add_ringDist, htok_prog_i]
          have h1 := ringDist_lt i (s.node i).black
          have h2 := ringDist_lt i tok.black
          omega
      change FTFullInv s1
      refine
        { base := hbase1
          announced_terminated := fun hann => by simp [s1, hann_none] at hann
          knownCrashed_mono := fun ha x j k hlt' hkn hx => ?_
          lastTok_prop := fun ha u hpos => ?_
          activeTok_arc := fun ha p hp hcur => ?_
          activeTok_good := fun ha p hp hcur C c hcv => ?_ }
      · by_cases hki : k = i
        · subst hki
          exfalso
          by_cases hji : j = k
          · subst hji; exact Nat.lt_irrefl _ hlt'
          · rw [hnn_i, hnn_ne j hji] at hlt'
            have := hfull.base.progress_window j k hi_alive; omega
        · by_cases hji : j = i
          · subst hji
            simp only [s1, Function.update_self] at hkn ⊢
            simp only [s1, Function.update_of_ne hki] at hx
            have hk_not_ci1 : k ∉ nd.knownCrashed ∪ tok.crashed := fun h =>
              hkn (hci1_sub_ci2 (hci1_eq.symm ▸ h))
            by_cases hx_nd : x ∈ nd.knownCrashed
            · exact hci1_sub_ci2 (hci1_eq.symm ▸ Finset.mem_union_left _ hx_nd)
            · exact hci1_sub_ci2 (hci1_eq.symm ▸ Finset.mem_union_right _
                (harc1 x k hk_not_ci1 hx hx_nd))
          · rw [hnn_ne k hki, hnn_ne j hji] at hlt'
            simp only [s1, Function.update_of_ne hji, Function.update_of_ne hki] at hkn hx ⊢
            exact hfull.knownCrashed_mono ha x j k hlt' hkn hx
      · by_cases hui : u = i
        · subst hui
          simp only [s1, Function.update_self]
          refine ⟨fun x hx1 hx2 a ha' => ?_, fun x hlt' => ?_⟩
          · have hx_nd : x ∈ nd.knownCrashed := by
              rw [hci2_eq, Finset.mem_union] at hx1
              exact hx1.resolve_right hx2
            by_cases hai : a = u
            · subst hai; simp only [Function.update_self]
              exact hci1_sub_ci2 (hci1_eq.symm ▸ Finset.mem_union_left _ hx_nd)
            · simp only [Function.update_of_ne hai]
              have hlt : s.nodeNext u < s.nodeNext a :=
                lt_of_le_of_ne (hi_min a ha') fun h => hai (ftNodeNext_injective_mod h.symm)
              have hu_not_a : u ∉ (s.node a).knownCrashed := fun h =>
                hi_alive (hfull.base.known_sub_crashed a (Finset.mem_union_left _ h))
              exact hfull.knownCrashed_mono ha x a u hlt hu_not_a hx_nd
          · rw [hnn_i] at hlt'
            have hxu : x ≠ u := fun h => by rw [h, hnn_i] at hlt'; omega
            rw [hnn_ne x hxu] at hlt'
            by_contra hx_not
            have hx_not_ci1 : x ∉ nd.knownCrashed ∪ tok.crashed := fun h =>
              hx_not (hci1_sub_ci2 (hci1_eq.symm ▸ h))
            have hge := htok_prog_i ▸ harc2 x hx_not_ci1
            omega
        · simp only [s1, Function.update_of_ne hui] at hpos ⊢
          obtain ⟨h1, h2⟩ := hfull.lastTok_prop ha u hpos
          refine ⟨fun x hx1 hx2 a ha' => ?_, fun x hlt' => ?_⟩
          · by_cases hai : a = i
            · subst hai
              simp only [Function.update_self]
              exact hci1_sub_ci2
                (hci1_eq.symm ▸ Finset.mem_union_left _ (h1 x hx1 hx2 a hi_alive))
            · simp only [Function.update_of_ne hai]
              exact h1 x hx1 hx2 a ha'
          · rw [hnn_ne u hui] at hlt'
            by_cases hxi : x = i
            · subst hxi; rw [hnn_i] at hlt'
              have := hfull.base.progress_window u x hi_alive; omega
            · rw [hnn_ne x hxi] at hlt'; exact h2 x hlt'
      · simp only [s1, Multiset.mem_cons] at hp
        rcases hp with rfl | hp'
        · have hne := hcur_nxt1_ne hcur
          have hunion_sub := hunion_sub_nxt hcur
          have hnd_sub := hnd_sub_nxt hcur
          have hkc_nxt : (s1.node nxt1).knownCrashed = (s.node nxt1).knownCrashed := by
            simp [s1, hne]
          refine ⟨?_, ?_, ?_⟩
          · intro x k hk hx1 hx2
            rw [hkc_nxt] at hk hx2
            by_cases hki : k = i
            · subst hki
              simp only [s1, Function.update_self] at hx1
              rw [hci2_eq, Finset.mem_union] at hx1
              exact hx1.resolve_left fun h => hx2 (hnd_sub h)
            · simp only [s1, Function.update_of_ne hki] at hx1
              have hk_not_ci1 : k ∉ nd.knownCrashed ∪ tok.crashed := fun h =>
                hk (hunion_sub (Finset.mem_union_left _ (hci1_eq.symm ▸ h)))
              have hx_not_nd : x ∉ nd.knownCrashed := fun h => hx2 (hnd_sub h)
              have hx_tc := harc1 x k hk_not_ci1 hx1 hx_not_nd
              have hx_ct1 : x ∈ ct1 := Finset.mem_sdiff.mpr ⟨hx_tc, hx_not_nd⟩
              unfold newTok; split_ifs
              · exact Finset.mem_union_left _ hx_ct1
              · exact hx_ct1
          · intro x hx
            rw [hkc_nxt] at hx
            rw [hnewTok_prog]
            by_cases hxi : x = i
            · subst hxi; rw [hnn_i]
              exact Nat.add_le_add_left (le_of_lt (ringDist_lt x nxt1)) _
            · rw [hnn_ne x hxi]
              have hx_not_u : x ∉ ci1 ∪ rep1 := fun h => hx (hunion_sub h)
              have hx_ge : s.nodeNext i ≤ s.nodeNext x :=
                htok_prog_i ▸ harc2 x (by
                  rw [← hci1_eq]; exact fun h => hx_not_u (Finset.mem_union_left _ h))
              by_contra hlt_x
              have hlt1 : s.nodeNext i < s.nodeNext x :=
                lt_of_le_of_ne hx_ge fun h => hxi (ftNodeNext_injective_mod h.symm)
              have hdist := ftNodeNext_eq_add_ringDist (le_of_lt hlt1)
                (by have := ringDist_lt i nxt1; omega)
              exact hx_not_u (hnxt1_bet x ⟨(ringDist_pos_iff i x).mpr hxi, by omega⟩)
          · intro x k hx1 hx2 hk
            rw [hkc_nxt] at hk
            have hki : k ≠ i := by
              intro heq; subst heq
              simp only [s1, Function.update_self] at hx2
              exact hx2 (hci2_eq.symm ▸ Finset.mem_union_right _ hx1)
            rw [hnn_ne k hki]
            simp only [s1, Function.update_of_ne hki] at hx2
            by_cases hrep : rep1 = ∅
            · have hxt : x ∈ tok.crashed := by
                simp only [newTok, hrep, ne_eq, not_true_eq_false, ↓reduceIte, ct1,
                  Finset.mem_sdiff] at hx1
                exact hx1.1
              have hk_not_ci1 : k ∉ nd.knownCrashed ∪ tok.crashed := fun h =>
                hk (hunion_sub (Finset.mem_union_left _ (hci1_eq.symm ▸ h)))
              exact le_trans (harc3 x k hxt hx2 hk_not_ci1) (hhor_ge_old hne).2
            · rw [hhor_rep_ne hne hrep]
              exact le_of_lt (hfull.base.progress_window k i hi_alive)
        · exact absurd hcur (hno_old_cur p hp')
      · simp only [s1, Multiset.mem_cons] at hp
        rcases hp with rfl | hp'
        · have hne := hcur_nxt1_ne hcur
          by_cases hall_le : ∀ j : Fin N, j ∉ C → s1.nodeNext j ≤ c
          · exact cutExcess_good_of_all_le hbase1 newTok C c hall_le
              (fun j hj => ftCutValid_known_sub hcv hj)
          · push Not at hall_le
            obtain ⟨j₀, hj₀C, hj₀_gt⟩ := hall_le
            have hrep_empty : rep1 = ∅ := by
              by_contra hrep_ne
              have hhor_c : s.nodeNext i + N ≤ c := hhor_rep_ne hne hrep_ne ▸ hcv.2.2.1
              by_cases hj₀i : j₀ = i
              · subst hj₀i; rw [hnn_i] at hj₀_gt; omega
              · rw [hnn_ne j₀ hj₀i] at hj₀_gt
                have := hfull.base.progress_window j₀ i hi_alive; omega
            have hc_lt_i : c < s1.nodeNext i := by
              by_contra hle_i
              rw [hnn_i] at hle_i
              by_cases hj₀i : j₀ = i
              · subst hj₀i; rw [hnn_i] at hj₀_gt; omega
              · rw [hnn_ne j₀ hj₀i] at hj₀_gt
                have := hfull.base.progress_window j₀ i hi_alive; omega
            have hi_notC : i ∉ C := fun h => hi_alive (hcv.2.1 h)
            have hci1_eq_C : ci1 = C := by
              have := hcv.2.2.2.2.2 i hi_notC hc_lt_i
              simpa [s1, ci2, hrep_empty] using this
            have hi_le_c : s.nodeNext i ≤ c := by
              have h1 : s.nodeNext i ≤ FTState.tokProg nxt1 newTok := by
                rw [hnewTok_prog]; omega
              have h2 : FTState.tokProg nxt1 newTok ≤ FTState.tokHorizon nxt1 newTok :=
                Nat.le_add_right _ _
              exact le_trans (le_trans h1 h2) hcv.2.2.1
            have hcv_old : FTCutValid s i tok C c := by
              refine ⟨by rw [← hci1_eq_C, hci1_eq]; exact Finset.subset_union_right,
                hcv.2.1, le_trans (hhor_ge_old hne).2 hcv.2.2.1, ?_, ?_, ?_⟩
              · intro j hj
                rw [htok_prog_i]
                by_cases hji : j = i
                · subst hji; exact le_rfl
                · have hge := hcv.2.2.2.1 j hj
                  rw [hnewTok_prog, hnn_ne j hji] at hge; omega
              · intro j hj hle
                by_cases hji : j = i
                · subst hji
                  exact ⟨by rw [← hci1_eq_C, hci1_eq]; exact Finset.subset_union_left,
                    le_trans (hhor_ge_old hne).1 hcv.2.2.1⟩
                · have h5 := hcv.2.2.2.2.1 j hj (by rw [hnn_ne j hji]; exact hle)
                  rw [FTState.nodeHorizon_eq_add_ringDist, hnn_ne j hji] at h5
                  rw [FTState.nodeHorizon_eq_add_ringDist]
                  simpa [s1, hji] using h5
              · intro j hj hlt
                have hji : j ≠ i := fun h => by rw [h] at hlt; omega
                have h6 := hcv.2.2.2.2.2 j hj (by rw [hnn_ne j hji]; exact hlt)
                simpa [s1, hji] using h6
            have hcs_eq : s1.cutSum newTok C c = s.cutSum tok C c := by
              let U := Finset.univ \ C
              have hiU : i ∈ U := by simp [U, hi_notC]
              have hnt_cnt : newTok.count =
                  Function.update tok.count i (∑ u ∈ U, (s.node i).count u) := by
                simp [newTok, hrep_empty, tokCount1, hci1_eq_C, U, nd]
              have hf1_eq : U.filter (fun j => c < s1.nodeNext j) =
                  insert i (U.filter fun j => c < s.nodeNext j) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_insert]
                by_cases hji : j = i
                · subst hji; simp [hiU, hc_lt_i]
                · simp [hji, hnn_ne j hji]
              have hf2_eq : U.filter (fun j => s.nodeNext j ≤ c) =
                  insert i (U.filter fun j => s1.nodeNext j ≤ c) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_insert]
                by_cases hji : j = i
                · subst hji; simp [hiU, hi_le_c]
                · simp [hji, hnn_ne j hji]
              have hi_not_f1 : i ∉ U.filter (fun j => c < s.nodeNext j) := by
                simp [Nat.not_lt.mpr hi_le_c]
              have hi_not_f2 : i ∉ U.filter (fun j => s1.nodeNext j ≤ c) := by
                simp [Nat.not_le.mpr hc_lt_i]
              rw [FTState.cutSum_eq_sum_add_sum, FTState.cutSum_eq_sum_add_sum]
              change (∑ j ∈ U.filter (fun j => c < s1.nodeNext j), newTok.count j) +
                (∑ j ∈ U.filter (fun j => s1.nodeNext j ≤ c), ∑ u ∈ U, (s1.node j).count u) =
                (∑ j ∈ U.filter (fun j => c < s.nodeNext j), tok.count j) +
                (∑ j ∈ U.filter (fun j => s.nodeNext j ≤ c), ∑ u ∈ U, (s.node j).count u)
              rw [hf1_eq, Finset.sum_insert hi_not_f1, hf2_eq, Finset.sum_insert hi_not_f2,
                hnt_cnt, Function.update_self]
              have hs1 : ∑ j ∈ U.filter (fun j => c < s.nodeNext j),
                  Function.update tok.count i (∑ u ∈ U, (s.node i).count u) j =
                  ∑ j ∈ U.filter (fun j => c < s.nodeNext j), tok.count j :=
                Finset.sum_congr rfl fun j hj =>
                  Function.update_of_ne (fun (h : j = i) => hi_not_f1 (h ▸ hj)) _ _
              have hs2 : ∑ j ∈ U.filter (fun j => s1.nodeNext j ≤ c),
                  ∑ u ∈ U, (s1.node j).count u =
                  ∑ j ∈ U.filter (fun j => s1.nodeNext j ≤ c),
                  ∑ u ∈ U, (s.node j).count u :=
                Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun u _ => by
                  have hji : j ≠ i := fun h => hi_not_f2 (h ▸ hj)
                  simp [s1, hji]
              rw [hs1, hs2]; omega
            obtain ⟨hphi, hpsi⟩ :=
              hfull.activeTok_good hann_none (i, tok) hmem_tok hcur_i C c hcv_old
            have hex : s1.cutExcess newTok C c = s.cutExcess tok C c := by
              rw [FTState.cutExcess_eq_cutSum_sub, FTState.cutExcess_eq_cutSum_sub, hcs_eq]
            rw [hex]
            refine ⟨hphi, fun hor => hpsi ?_⟩
            rcases hor with ⟨j, hj, hlt', hactj⟩ | hm
            · have hji : j ≠ i := by
                intro heq; subst heq
                simp [s1, nd, hpass] at hactj
              exact Or.inl ⟨j, hj, by rwa [← hnn_ne j hji], by simpa [s1, hji] using hactj⟩
            · exact Or.inr hm
        · exact absurd hcur (hno_old_cur p hp')

/-- `FTFullInv` is preserved by every single transition of `ftLTS N`. -/
theorem ftFullInv_trInv [NeZero N] : (ftLTS N).TrInv (FTFullInv (N := N)) := by
  intro s a s' htr hfull
  cases a with
  | internal i =>
    obtain ⟨_, rfl⟩ := ftTr_internal_iff.mp htr; exact hfull
  | postAnnounceIdle =>
    obtain ⟨_, rfl⟩ := ftTr_postAnnounceIdle_iff.mp htr; exact hfull
  | becomePassive i =>
    obtain ⟨_, rfl⟩ := ftTr_becomePassive_iff.mp htr
    exact ftFullInv_step_becomePassive hfull htr
  | sendBasic src dst =>
    obtain ⟨⟨hsrc_alive, hsrc_act, _, _⟩, rfl⟩ := ftTr_sendBasic_iff.mp htr
    exact ftFullInv_step_sendBasic hfull hsrc_alive hsrc_act htr
  | recvBasic src dst mSeq =>
    obtain ⟨⟨hdst_alive, hmem⟩, rfl⟩ := ftTr_recvBasic_iff.mp htr
    exact ftFullInv_step_recvBasic hfull hdst_alive hmem htr
  | crash c =>
    obtain ⟨hc_alive, rfl⟩ := ftTr_crash_iff.mp htr
    exact ftFullInv_step_crash hfull hc_alive htr
  | discardToken i tok =>
    obtain ⟨_, rfl⟩ := ftTr_discardToken_iff.mp htr
    exact
      { base := ftBaseInv_trInv _ _ _ htr hfull.base
        announced_terminated := fun hann => (hfull.announced_terminated hann).step htr
        knownCrashed_mono := hfull.knownCrashed_mono
        lastTok_prop := hfull.lastTok_prop
        activeTok_arc := fun ha p hp hcur =>
          hfull.activeTok_arc ha p (Multiset.mem_of_mem_erase hp) hcur
        activeTok_good := fun ha p hp hcur =>
          hfull.activeTok_good ha p (Multiset.mem_of_mem_erase hp) hcur }
  | soleSurvivorAnnounce i =>
    obtain ⟨⟨hi_alive, hnext_i, hpass, _⟩, rfl⟩ := ftTr_soleSurvivorAnnounce_iff.mp htr
    have hbase' := ftBaseInv_trInv _ _ _ htr hfull.base
    have hall := hfull.base.next_eq_self_all i hnext_i
    have hsub := hfull.base.known_sub_crashed i
    have hterm : (s.soleSurvivorAnnounceState i).Terminated := by
      refine ⟨fun a ha => ?_, fun m hm => ?_⟩
      · have hai : a = i := by by_contra hne; exact ha (hsub (hall a hne))
        subst hai; simpa using hpass
      · by_cases hdst_cr : m.dst ∈ s.crashed
        · exact Or.inl hdst_cr
        · have hdi : m.dst = i := by by_contra hne; exact hdst_cr (hsub (hall m.dst hne))
          have hne : m.src ≠ i := hdi ▸ (hfull.base.basicMsg_ok m hm).1
          exact Or.inr (by rw [hdi]; simp [hall m.src hne])
    exact
      { base := hbase'
        announced_terminated := fun _ => hterm
        knownCrashed_mono := fun ha => by simp at ha
        lastTok_prop := fun ha => by simp at ha
        activeTok_arc := fun ha => by simp at ha
        activeTok_good := fun ha => by simp at ha }
  | failureDetector i j =>
    obtain ⟨⟨hi_alive, hj_cr, hj_new⟩, rfl⟩ := ftTr_failureDetector_iff.mp htr
    exact ftFullInv_step_fd hfull hi_alive hj_cr hj_new htr
  | recvToken i tok =>
    obtain ⟨⟨hi_alive, hmem_tok, hseq_eq, hpass, hann_none⟩, rfl⟩ := ftTr_recvToken_iff.mp htr
    exact ftFullInv_step_recvToken hfull hi_alive hmem_tok hseq_eq hpass hann_none htr

/-- Every reachable configuration of `ftLTS N` satisfies `FTFullInv`. -/
theorem ftReachable_fullInv [NeZero N] {initActive : Fin N → Bool} {s : FTState N}
    (hr : FTReachable initActive s) : FTFullInv s := by
  obtain ⟨tr, hmtr⟩ := hr
  exact LTS.mtrInv_of_trInv (ftFullInv_trInv (N := N)) _ tr s hmtr (ftFullInv_init initActive)

/-- **Safety of Fault-Tolerant Safra (Theorem 2, Safety; `main.tex:519-534`)**: whenever any node
has announced termination in a reachable configuration of Algorithms 5–10, the system is genuinely
terminated (`s.Terminated`). -/
theorem ft_safety [NeZero N] {initActive : Fin N → Bool} {s : FTState N}
    (hr : FTReachable initActive s) (hann : s.announced.isSome) : s.Terminated :=
  (ftReachable_fullInv hr).announced_terminated hann

/-- Point-of-announcement Safety refinement: whenever an unannounced reachable configuration
transitions in one step to a state where node `i` announces termination, `i` is alive in `s'` and
`s'.Terminated` holds. -/
theorem ft_safety_at_announce [NeZero N] {initActive : Fin N → Bool} {s s' : FTState N}
    {a : FTAction N} {i : Fin N}
    (hr : FTReachable initActive s) (htr : (ftLTS N).Tr s a s')
    (hpre : s.announced = none) (hpost : s'.announced = some i) :
    i ∉ s'.crashed ∧ s'.Terminated := by
  have hterm : s'.Terminated := ft_safety (hr.step htr) (by simp [hpost])
  refine ⟨?_, hterm⟩
  cases a with
  | internal _ => obtain ⟨_, rfl⟩ := ftTr_internal_iff.mp htr; rw [hpre] at hpost; cases hpost
  | postAnnounceIdle =>
    obtain ⟨_, rfl⟩ := ftTr_postAnnounceIdle_iff.mp htr; rw [hpre] at hpost; cases hpost
  | becomePassive _ =>
    obtain ⟨_, rfl⟩ := ftTr_becomePassive_iff.mp htr
    simp [hpre] at hpost
  | sendBasic _ _ =>
    obtain ⟨_, rfl⟩ := ftTr_sendBasic_iff.mp htr; simp [hpre] at hpost
  | recvBasic _ _ _ =>
    obtain ⟨_, rfl⟩ := ftTr_recvBasic_iff.mp htr; simp [hpre] at hpost
  | crash _ =>
    obtain ⟨_, rfl⟩ := ftTr_crash_iff.mp htr; simp [hpre] at hpost
  | discardToken _ _ =>
    obtain ⟨_, rfl⟩ := ftTr_discardToken_iff.mp htr; simp [hpre] at hpost
  | failureDetector _ _ =>
    obtain ⟨_, rfl⟩ := ftTr_failureDetector_iff.mp htr; simp [hpre] at hpost
  | soleSurvivorAnnounce u =>
    obtain ⟨⟨hu_alive, _, _, _⟩, rfl⟩ := ftTr_soleSurvivorAnnounce_iff.mp htr
    simp only [FTState.soleSurvivorAnnounceState_announced, Option.some.injEq] at hpost
    subst hpost; exact hu_alive
  | recvToken u tok =>
    obtain ⟨⟨hu_alive, _, _, _, _⟩, rfl⟩ := ftTr_recvToken_iff.mp htr
    let nd := s.node u
    let blk1 := furthest u nd.black tok.black
    let ct1 := tok.crashed \ nd.knownCrashed
    let ci1 := nd.knownCrashed ∪ ct1
    let rep1 := nd.report \ ct1
    let tokCount1 :=
      if blk1 = u ∨ rep1 = ∅ then
        Function.update tok.count u (∑ j ∈ Finset.univ \ ci1, nd.count j)
      else tok.count
    let needNS := decide (nd.next ∈ ct1)
    let nxt1 := if needNS then nextAliveFrom nd.next (ci1 ∪ rep1) else nd.next
    by_cases h1 : blk1 = u ∧ (∑ j ∈ Finset.univ \ ci1, tokCount1 j) = 0
    · rw [FTState.recvTokenState_of_announce1 s u tok h1] at hpost ⊢
      simp only [Option.some.injEq] at hpost; subst hpost; exact hu_alive
    · by_cases h2 : needNS = true ∧ nxt1 = u
      · rw [FTState.recvTokenState_of_announce2 s u tok h1 h2] at hpost ⊢
        simp only [Option.some.injEq] at hpost; subst hpost; exact hu_alive
      · rw [FTState.recvTokenState_of_forward s u tok h1 h2] at hpost
        simp [hpre] at hpost

end FTSafetyMain

end Papers.arxiv_2602_00272
