module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, "Turn Complexity and
   Bounded Languages", arXiv:2608.24259, https://arxiv.org/abs/2608.24259, DOI:
   https://doi.org/10.4204/EPTCS.451.18. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24259.InverseHomDefs

import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Chain
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith

/-!
# Inverse-Homomorphism Bijection and Turn Preservation (`Lemma \ref{lemma:inverseHomomorphism}`)

This module completes the proof of `Lemma \ref{lemma:inverseHomomorphism}` (`main.tex:636–655`):
constructing the turn-preserving bijection `invHomPDA_acceptingRunEquiv` between accepting runs of
`invHomPDA M w` on `x ∈ a₁* ⋯ aₘ*` and accepting runs of `M` on `h(x)`, establishing
`(invHomPDA M w).language = invHomLang w M.language`, and deducing exact preservation of
`AcceptsInTurns`, `minTurnsWord`, and `AcceptsInFiniteTurns`.
-/

public section

namespace Papers.arxiv_2608_24259

private lemma invHom_fetch_unique {Q α Γ : Type} {m : ℕ} [DecidableEq Q] [DecidableEq Γ]
    (M : PDA Q α Γ) (w : Fin m → List α) :
    ∀ (l : List (PDA.Config (InvHomState Q w) (Fin m) (InvHomStack Γ))) (hne : l ≠ [])
      (q : Q) (last : Option (Fin m)) (x : List (Fin m)) (stk : List Γ) (s_end : InvHomState Q w),
      stk ≠ [] →
      l.head hne = ⟨.fetch q last, x, markStack stk⟩ →
      l.getLast hne = ⟨s_end, [], []⟩ →
      l.IsChain (invHomPDA M w).Step →
      ∃ (zeros : List (Fin m)) (i : Fin m) (hi : 0 < (w i).length) (x' : List (Fin m))
        (tail : List (PDA.Config (InvHomState Q w) (Fin m) (InvHomStack Γ))),
        x = zeros ++ i :: x' ∧ homWord w zeros = [] ∧ IsNonDecFrom last (zeros ++ [i]) ∧
        l = ⟨.fetch q last, x, markStack stk⟩ ::
            fetchConfigs (w := w) q (markStack stk) i hi x' last zeros ++ tail ∧
        (∃ hne_c : (⟨.consume q (some i) ⟨i, ⟨0, hi⟩⟩, x', markStack stk⟩ :: tail) ≠ [],
          (⟨.consume q (some i) ⟨i, ⟨0, hi⟩⟩, x', markStack stk⟩ :: tail).IsChain
            (invHomPDA M w).Step ∧
          (⟨.consume q (some i) ⟨i, ⟨0, hi⟩⟩, x', markStack stk⟩ :: tail).getLast hne_c =
            ⟨s_end, [], []⟩) := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons c₀ rest ih =>
    intro hne q last x stk s_end hstkne hhead hlast hchain
    simp only [List.head_cons] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      have hstk : markStack stk = [] := congrArg PDA.Config.stack hlast
      have := length_markStack stk
      rw [hstk] at this
      exact absurd (List.eq_nil_of_length_eq_zero this.symm) hstkne
    | cons c₁ rest' =>
      rw [List.isChain_cons_cons] at hchain
      have hne1 : c₁ :: rest' ≠ [] := List.cons_ne_nil _ _
      have hlast1 : (c₁ :: rest').getLast hne1 = ⟨s_end, [], []⟩ := by
        simpa [List.getLast_cons hne1] using hlast
      cases stk with
      | nil => exact absurd rfl hstkne
      | cons A stkRest =>
        rw [markStack_cons] at hchain
        cases hstep : hchain.1 with
        | eps htr => simp [invHomPDA_transition_fetch_none] at htr
        | @sym _ s₁ j xs _ _ γ htr =>
          rw [invHomPDA_transition_fetch_some] at htr
          split_ifs at htr with hle hpos
          · simp only [Finset.mem_singleton, Prod.mk.injEq] at htr
            rcases htr with ⟨hs₁, hγ⟩
            subst hs₁ hγ
            have hmk : [InvHomStack.sym A stkRest.isEmpty] ++ markStack stkRest =
                markStack (A :: stkRest) := by rw [markStack_cons]; rfl
            simp only [hmk] at hchain hlast1 ⊢
            exact ⟨[], j, hpos, xs, rest', rfl, rfl, ⟨hle, trivial⟩,
              by simp [fetchConfigs_nil], List.cons_ne_nil _ _, hchain.2, hlast1⟩
          · simp only [Finset.mem_singleton, Prod.mk.injEq] at htr
            rcases htr with ⟨hs₁, hγ⟩
            subst hs₁ hγ
            have hmk : [InvHomStack.sym A stkRest.isEmpty] ++ markStack stkRest =
                markStack (A :: stkRest) := by rw [markStack_cons]; rfl
            simp only [hmk] at ih hchain hlast1 ⊢
            have hwj : w j = [] := List.eq_nil_of_length_eq_zero (by omega)
            rcases ih (List.cons_ne_nil _ _) q (some j) xs (A :: stkRest) s_end hstkne rfl
                hlast1 hchain.2 with
              ⟨zeros, i, hi, x', tail, hxs, hhz, hnd', hl', htail⟩
            refine ⟨j :: zeros, i, hi, x', tail, by rw [hxs]; rfl,
              by simp [homWord_cons, hwj, hhz], ⟨hle, hnd'⟩, ?_, htail⟩
            rw [hl']
            simp [fetchConfigs_cons, hxs]
          · simp at htr

private lemma splitFirstNonempty_eq_of_eq {α : Type} {m : ℕ} (w : Fin m → List α)
    {x zeros : List (Fin m)} {i : Fin m} {x' : List (Fin m)}
    (hx : x = zeros ++ i :: x') (hz : homWord w zeros = []) (hi : 0 < (w i).length)
    (hne : homWord w x ≠ []) :
    let s := splitFirstNonempty w x hne
    s.1 = zeros ∧ s.2.1 = i ∧ s.2.2.1 = x' := by
  subst hx
  exact splitFirstNonempty_eq w zeros i x' hz hi hne

private lemma invHom_run_eq_lift {Q α Γ : Type} {m : ℕ} [DecidableEq Q] [DecidableEq Γ]
    (M : PDA Q α Γ) (w : Fin m → List α) :
    ∀ (n : ℕ) (l : List (PDA.Config (InvHomState Q w) (Fin m) (InvHomStack Γ))) (hne : l ≠ [])
      (q : Q) (last : Option (Fin m)) (buf : Option (BufPos w)) (x : List (Fin m))
      (stk : List Γ) (s_end : InvHomState Q w),
      l.length ≤ n →
      stk ≠ [] →
      l.head hne = ⟨.sim q last buf, x, markStack stk⟩ →
      l.getLast hne = ⟨s_end, [], []⟩ →
      l.IsChain (invHomPDA M w).Step →
      ∃ (q_end : Q) (last' : Option (Fin m)),
        s_end = .drain q_end last' ∧
        IsNonDecFrom last x ∧
        ∃ hneM : l.filterMap projectInvHomCfg ≠ [],
          (l.filterMap projectInvHomCfg).head hneM = ⟨q, bufWord buf ++ homWord w x, stk⟩ ∧
          (l.filterMap projectInvHomCfg).getLast hneM = ⟨q_end, [], []⟩ ∧
          (l.filterMap projectInvHomCfg).IsChain M.Step ∧
          l = liftInvHomConfigs w (l.filterMap projectInvHomCfg) last buf x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hne q last buf x stk s_end hlen hstkne hhead hlast hchain
    cases l with
    | nil => exact absurd rfl hne
    | cons c₀ rest =>
      simp only [List.head_cons] at hhead
      subst hhead
      cases rest with
      | nil =>
        simp only [List.getLast_singleton] at hlast
        have hstk : markStack stk = [] := congrArg PDA.Config.stack hlast
        have := length_markStack stk
        rw [hstk] at this
        exact absurd (List.eq_nil_of_length_eq_zero this.symm) hstkne
      | cons c₁ rest' =>
        rw [List.isChain_cons_cons] at hchain
        have hne1 : c₁ :: rest' ≠ [] := List.cons_ne_nil _ _
        have hlast1 : (c₁ :: rest').getLast hne1 = ⟨s_end, [], []⟩ := by
          simpa [List.getLast_cons hne1] using hlast
        cases stk with
        | nil => exact absurd rfl hstkne
        | cons A stkRest =>
          -- Helper for a direct `simTargets` transition from `c₀` (either `ε` or buffered `sym`).
          have hdirect :
              ∀ (s₁ : InvHomState Q w) (γ₁ : List (InvHomStack Γ))
                (buf' : Option (BufPos w)) (a? : Option α),
                c₁ = ⟨s₁, x, γ₁ ++ markStack stkRest⟩ →
                (s₁, γ₁) ∈ simTargets w stkRest.isEmpty last buf' (M.transition q a? A) →
                (a? = none ∧ buf' = buf ∨
                  ∃ pos : BufPos w, buf = some pos ∧ a? = some (bufHead pos) ∧
                    buf' = bufTail pos) →
                ∃ (q_end : Q) (last' : Option (Fin m)),
                  s_end = .drain q_end last' ∧
                  IsNonDecFrom last x ∧
                  ∃ hneM : ((⟨.sim q last buf, x,
                    markStack (A :: stkRest)⟩ :: c₁ :: rest').filterMap
                      projectInvHomCfg) ≠ [],
                    ((⟨.sim q last buf, x, markStack (A :: stkRest)⟩ :: c₁ :: rest').filterMap
                        projectInvHomCfg).head hneM =
                      ⟨q, bufWord buf ++ homWord w x, A :: stkRest⟩ ∧
                    ((⟨.sim q last buf, x, markStack (A :: stkRest)⟩ :: c₁ :: rest').filterMap
                        projectInvHomCfg).getLast hneM = ⟨q_end, [], []⟩ ∧
                    ((⟨.sim q last buf, x, markStack (A :: stkRest)⟩ :: c₁ :: rest').filterMap
                        projectInvHomCfg).IsChain M.Step ∧
                    (⟨.sim q last buf, x, markStack (A :: stkRest)⟩ :: c₁ :: rest') =
                      liftInvHomConfigs w
                        ((⟨.sim q last buf, x, markStack (A :: stkRest)⟩ :: c₁ :: rest').filterMap
                          projectInvHomCfg) last buf x := by
            intro s₁ γ₁ buf' a? hc₁ htr hmatch
            rw [mem_simTargets_iff] at htr
            rcases htr with ⟨⟨p, γ⟩, hMtr, hfilt, hEq⟩
            have hstepM : M.Step ⟨q, bufWord buf ++ homWord w x, A :: stkRest⟩
                ⟨p, bufWord buf' ++ homWord w x, γ ++ stkRest⟩ := by
              rcases hmatch with ⟨rfl, rfl⟩ | ⟨pos, rfl, rfl, rfl⟩
              · exact .eps hMtr
              · rw [bufWord_some, List.cons_append]; exact .sym hMtr
            have hlen_cmp :
                (bufWord buf' ++ homWord w x).length = (bufWord buf ++ homWord w x).length ↔
                  a? = none := by
              rcases hmatch with ⟨rfl, rfl⟩ | ⟨pos, rfl, rfl, rfl⟩
              · simp
              · rw [bufWord_some, List.cons_append]
                simp
            cases hbot : stkRest.isEmpty && γ.isEmpty with
            | true =>
              simp only [hbot, ↓reduceIte, Prod.mk.injEq] at hEq
              simp only [hbot, Bool.not_true, Bool.false_or, Option.isNone_iff_eq_none] at hfilt
              rcases hEq with ⟨hs₁, hγ₁⟩
              subst hs₁ hγ₁ hfilt
              simp only [Bool.and_eq_true, List.isEmpty_iff] at hbot
              rcases hbot with ⟨hstk_nil, hγ_nil⟩
              subst hstk_nil hγ_nil
              have hc₁' : c₁ = ⟨.drain p last, x, [.done]⟩ := by simpa [markStack_nil] using hc₁
              rcases drain_run_unique M w (c₁ :: rest') hne1 p last x s_end
                  (by simp [hc₁']) hlast1 hchain.2 with ⟨hnd, hhom0, hdeq⟩
              rcases drainConfigs_getLast (Γ := Γ) (w := w) p last x with ⟨last', hdl⟩
              have hsend : s_end = .drain p last' := by
                have h2 : (drainConfigs (Γ := Γ) (w := w) p last x).getLast
                    (drainConfigs_ne_nil p last x) = (c₁ :: rest').getLast hne1 := by
                  congr 1; exact hdeq.symm
                rw [hdl, hlast1] at h2
                exact (congrArg PDA.Config.state h2).symm
              have hfm_eq : (⟨.sim q last buf, x, markStack [A]⟩ :: c₁ :: rest').filterMap
                  projectInvHomCfg =
                  [⟨q, bufWord buf ++ homWord w x, [A]⟩, ⟨p, [], []⟩] := by
                rw [hdeq, List.filterMap_cons, projectInvHomCfg_sim, unmarkStack_markStack,
                  drainConfigs_filterMap]
              refine ⟨p, last', hsend, hnd, by rw [hfm_eq]; exact List.cons_ne_nil _ _,
                by simp only [hfm_eq]; rfl, by simp only [hfm_eq]; rfl, ?_, ?_⟩
              · rw [hfm_eq, List.isChain_cons_cons]
                refine ⟨?_, List.isChain_singleton _⟩
                simpa [bufWord_none, hhom0] using hstepM
              · rw [hfm_eq, hdeq]
                rcases hmatch with ⟨rfl, hbuf_none⟩ | ⟨pos, rfl, rfl, hbt_none⟩
                · subst hbuf_none
                  rw [liftInvHomConfigs_eq_len _ _ _ _ _ _ _ (by simp [hhom0])]
                  simp
                · rw [liftInvHomConfigs_ne_len_some _ _ _ _ _ _ _ (by rw [bufWord_some]; simp)]
                  simp
            | false =>
              simp only [hbot, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq
              rcases hEq with ⟨hs₁, hγ₁⟩
              subst hs₁ hγ₁
              have hne_stk1 : γ ++ stkRest ≠ [] := by
                intro h
                rcases List.append_eq_nil_iff.1 h with ⟨hγ, hs⟩
                simp [hγ, hs] at hbot
              have hstk_eq : pushStack stkRest.isEmpty γ ++ markStack stkRest =
                  markStack (γ ++ stkRest) := pushStack_append_markStack γ stkRest
              have hc₁' : c₁ = ⟨.sim p last buf', x, markStack (γ ++ stkRest)⟩ := by
                rw [hc₁, hstk_eq]
              have hlen1 : (c₁ :: rest').length < n := by simp at hlen; omega
              rcases ih _ hlen1 (c₁ :: rest') hne1 p last buf' x (γ ++ stkRest) s_end le_rfl
                  hne_stk1 (by simp [hc₁']) hlast1 hchain.2 with
                ⟨q_end, last', hsend, hnd, hneM, hhdM, hltM, hchM, hlift⟩
              have hfm_cons : (⟨.sim q last buf, x,
                markStack (A :: stkRest)⟩ :: c₁ :: rest').filterMap
                  projectInvHomCfg =
                  ⟨q, bufWord buf ++ homWord w x, A :: stkRest⟩ ::
                    (c₁ :: rest').filterMap projectInvHomCfg := by
                rw [List.filterMap_cons, projectInvHomCfg_sim, unmarkStack_markStack]
              refine ⟨q_end, last', hsend, hnd, by rw [hfm_cons]; exact List.cons_ne_nil _ _,
                by simp only [hfm_cons]; rfl,
                by simp only [hfm_cons, List.getLast_cons hneM, hltM], ?_, ?_⟩
              · rw [hfm_cons]
                cases hm : (c₁ :: rest').filterMap projectInvHomCfg with
                | nil => exact absurd hm hneM
                | cons y ys =>
                  have hy : y = ⟨p, bufWord buf' ++ homWord w x, γ ++ stkRest⟩ := by
                    simpa [hm] using hhdM
                  rw [List.isChain_cons_cons]
                  exact ⟨hy ▸ hstepM, hm ▸ hchM⟩
              · rw [hfm_cons]
                cases hm : (c₁ :: rest').filterMap projectInvHomCfg with
                | nil => exact absurd hm hneM
                | cons y ys =>
                  have hy : y = ⟨p, bufWord buf' ++ homWord w x, γ ++ stkRest⟩ := by
                    simpa [hm] using hhdM
                  subst hy
                  have hemp_f : (γ ++ stkRest).isEmpty = false :=
                    List.isEmpty_eq_false_iff.2 hne_stk1
                  rw [hm] at hlift
                  rcases hmatch with ⟨rfl, rfl⟩ | ⟨pos, rfl, rfl, rfl⟩
                  · rw [liftInvHomConfigs_eq_len]
                    · simp [hemp_f, ← hlift]
                    · rfl
                  · have hne_l : (bufWord (bufTail pos) ++ homWord w x).length ≠
                        (bufWord (some pos) ++ homWord w x).length := by
                      rw [bufWord_some]; simp
                    rw [liftInvHomConfigs_ne_len_some _ _ _ _ _ _ _ hne_l]
                    simp [hemp_f, ← hlift]
          -- Now case-split on the first step `hchain.1`.
          have hstep0 : (invHomPDA M w).Step ⟨.sim q last buf, x, markStack (A :: stkRest)⟩ c₁ :=
            hchain.1
          rw [markStack_cons] at hstep0
          cases hstep0 with
          | @eps _ s₁ _ _ _ γ₁ htr =>
            cases buf with
            | none =>
              exact hdirect s₁ γ₁ none none rfl htr (Or.inl ⟨rfl, rfl⟩)
            | some pos =>
              rw [invHomPDA_transition_sim_some_none, Finset.mem_union] at htr
              rcases htr with htr | htr
              · exact hdirect s₁ γ₁ (some pos) none rfl htr (Or.inl ⟨rfl, rfl⟩)
              · exact hdirect s₁ γ₁ (bufTail pos) (some (bufHead pos)) rfl htr
                  (Or.inr ⟨pos, rfl, rfl, rfl⟩)
          | @sym _ s₁ j xs _ _ γ₁ htr =>
            cases buf with
            | some pos => simp [invHomPDA_transition_sim_some_some] at htr
            | none =>
              rw [invHomPDA_transition_sim_none_some] at htr
              split_ifs at htr with hle hpos
              · -- Directly entered `.consume q (some j) ⟨j, ⟨0, hpos⟩⟩` (`zeros = []`).
                simp only [Finset.mem_singleton, Prod.mk.injEq] at htr
                rcases htr with ⟨hs₁, hγ₁⟩
                subst hs₁ hγ₁
                simp only [List.singleton_append] at hchain hlast1 ⊢
                set pos : BufPos w := ⟨j, ⟨0, hpos⟩⟩
                have hhom_ne : homWord w (j :: xs) ≠ [] := by
                  simp only [homWord_cons, ne_eq, List.append_eq_nil_iff, not_and]
                  intro h0; exact absurd (List.length_eq_zero_iff.2 h0) (by omega)
                have hsplit_eq : splitFirstNonempty w (j :: xs) hhom_ne =
                    ⟨[], j, xs, rfl, rfl, hpos⟩ :=
                  splitFirstNonempty_cons_pos w j xs hpos hhom_ne
                -- Step from `.consume q (some j) pos`.
                cases rest' with
                | nil =>
                  simp only [List.getLast_singleton] at hlast1
                  have := congrArg PDA.Config.stack hlast1; simp at this
                | cons c₂ rest'' =>
                  have hc12 := hchain.2
                  rw [List.isChain_cons_cons] at hc12
                  have hne2 : c₂ :: rest'' ≠ [] := List.cons_ne_nil _ _
                  have hlast2 : (c₂ :: rest'').getLast hne2 = ⟨s_end, [], []⟩ := by
                    simpa [List.getLast_cons hne2] using hlast1
                  have hstep2 := hc12.1
                  cases hstep2 with
                  | sym htr2 => simp [invHomPDA_transition_consume_some] at htr2
                  | @eps _ s₂ _ _ _ γ₂ htr2 =>
                    rw [invHomPDA_transition_consume_none, mem_simTargets_iff] at htr2
                    rcases htr2 with ⟨⟨p, γ⟩, hMtr, hfilt, hEq⟩
                    have hwi_eq : homWord w (j :: xs) =
                        bufHead pos :: (bufWord (bufTail pos) ++ homWord w xs) := by
                      rw [homWord_cons]
                      have hbw : bufWord (some pos) = w j := bufWord_zero j hpos
                      rw [← hbw, bufWord_some, List.cons_append]
                    have hstepM : M.Step ⟨q, homWord w (j :: xs), A :: stkRest⟩
                        ⟨p, bufWord (bufTail pos) ++ homWord w xs, γ ++ stkRest⟩ := by
                      rw [hwi_eq]; exact .sym hMtr
                    cases hbot : stkRest.isEmpty && γ.isEmpty with
                    | true =>
                      simp only [hbot, ↓reduceIte, Prod.mk.injEq] at hEq
                      simp only [hbot, Bool.not_true, Bool.false_or,
                        Option.isNone_iff_eq_none] at hfilt
                      rcases hEq with ⟨hs₂, hγ₂⟩
                      subst hs₂ hγ₂
                      simp only [Bool.and_eq_true, List.isEmpty_iff] at hbot
                      rcases hbot with ⟨hstk_nil, hγ_nil⟩
                      subst hstk_nil hγ_nil
                      simp only [List.isEmpty_nil] at hlast2 hc12 ⊢
                      rcases drain_run_unique M w (⟨.drain p (some j), xs,
                        [.done] ++ markStack []⟩ ::
                          rest'') hne2 p (some j) xs s_end (by simp [markStack_nil]) hlast2
                            hc12.2 with ⟨hnd_xs, hhom_xs, hdeq⟩
                      rcases drainConfigs_getLast (Γ := Γ) (w := w) p (some j) xs with ⟨last', hdl⟩
                      have hsend : s_end = .drain p last' := by
                        have h2 : (drainConfigs (Γ := Γ) (w := w) p (some j) xs).getLast
                            (drainConfigs_ne_nil p (some j) xs) =
                            (⟨.drain p (some j), xs, [.done] ++ markStack []⟩ :: rest'').getLast
                              hne2 := by
                          congr 1; exact hdeq.symm
                        rw [hdl, hlast2] at h2
                        exact (congrArg PDA.Config.state h2).symm
                      have hnone_c : projectInvHomCfg (w := w) (Γ := Γ)
                          ⟨.consume q (some j) pos, xs, .sym A true :: markStack []⟩ = none := rfl
                      have hfm_eq : (⟨.sim q last none, j :: xs, markStack [A]⟩ ::
                          ⟨.consume q (some j) pos, xs, .sym A true :: markStack []⟩ ::
                          ⟨.drain p (some j), xs, [.done] ++ markStack []⟩ :: rest'').filterMap
                            projectInvHomCfg =
                          [⟨q, homWord w (j :: xs), [A]⟩, ⟨p, [], []⟩] := by
                        rw [hdeq, List.filterMap_cons, projectInvHomCfg_sim, unmarkStack_markStack,
                          List.filterMap_cons, hnone_c, drainConfigs_filterMap]
                        rfl
                      refine ⟨p, last', hsend, ⟨hle, hnd_xs⟩,
                        by rw [hfm_eq]; exact List.cons_ne_nil _ _,
                        by simp only [hfm_eq]; rfl, by simp only [hfm_eq]; rfl, ?_, ?_⟩
                      · rw [hfm_eq, List.isChain_cons_cons]
                        refine ⟨?_, List.isChain_singleton _⟩
                        simpa [hfilt, bufWord_none, hhom_xs] using hstepM
                      · rw [hfm_eq, hdeq]
                        have hne_l : ([] : List α).length ≠ (homWord w (j :: xs)).length := by
                          rw [hwi_eq]; simp
                        rw [liftInvHomConfigs_ne_len_none _ _ _ _ _ _ hne_l hhom_ne, hsplit_eq]
                        simp [fetchConfigs_nil, markStack_singleton, pos]
                    | false =>
                      simp only [hbot, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq
                      rcases hEq with ⟨hs₂, hγ₂⟩
                      subst hs₂ hγ₂
                      have hne_stk1 : γ ++ stkRest ≠ [] := by
                        intro h; rcases List.append_eq_nil_iff.1 h with ⟨hγ, hs⟩; simp [hγ,
                          hs] at hbot
                      have hstk_eq : pushStack stkRest.isEmpty γ ++ markStack stkRest =
                          markStack (γ ++ stkRest) := pushStack_append_markStack γ stkRest
                      have hlen2 : (⟨.sim p (some j) (bufTail pos), xs,
                          pushStack stkRest.isEmpty γ ++ markStack stkRest⟩
                            :: rest'').length < n := by
                        simp only [List.length_cons] at hlen ⊢; omega
                      rcases ih _ hlen2 _ hne2 p (some j) (bufTail pos) xs (γ ++ stkRest) s_end
                          le_rfl hne_stk1 (by simp only [List.head_cons,
                            hstk_eq]) hlast2 hc12.2 with
                        ⟨q_end, last', hsend, hnd_xs, hneM, hhdM, hltM, hchM, hlift⟩
                      have hfm_cons : (⟨.sim q last none, j :: xs, markStack (A :: stkRest)⟩ ::
                          ⟨.consume q (some j) pos, xs,
                            .sym A stkRest.isEmpty :: markStack stkRest⟩ ::
                          ⟨.sim p (some j) (bufTail pos), xs,
                            pushStack stkRest.isEmpty γ ++ markStack stkRest⟩ :: rest'').filterMap
                              projectInvHomCfg =
                          ⟨q, homWord w (j :: xs), A :: stkRest⟩ ::
                            (⟨.sim p (some j) (bufTail pos), xs,
                              pushStack stkRest.isEmpty γ ++ markStack stkRest⟩ :: rest'').filterMap
                                projectInvHomCfg := by
                        simp only [List.filterMap_cons, projectInvHomCfg_sim,
                          projectInvHomCfg_consume, unmarkStack_markStack,
                          bufWord_none, List.nil_append]
                      refine ⟨q_end, last', hsend, ⟨hle, hnd_xs⟩,
                        by rw [hfm_cons]; exact List.cons_ne_nil _ _,
                        by simp only [hfm_cons]; rfl,
                        by simp only [hfm_cons, List.getLast_cons hneM, hltM], ?_, ?_⟩
                      · rw [hfm_cons]
                        cases hm : (⟨.sim p (some j) (bufTail pos), xs,
                            pushStack stkRest.isEmpty γ ++ markStack stkRest⟩ :: rest'').filterMap
                              projectInvHomCfg with
                        | nil => exact absurd hm hneM
                        | cons y ys =>
                          have hy : y = ⟨p, bufWord (bufTail pos) ++ homWord w xs,
                            γ ++ stkRest⟩ := by
                            simpa [hm] using hhdM
                          rw [List.isChain_cons_cons]
                          exact ⟨hy ▸ hstepM, hm ▸ hchM⟩
                      · rw [hfm_cons]
                        cases hm : (⟨.sim p (some j) (bufTail pos), xs,
                            pushStack stkRest.isEmpty γ ++ markStack stkRest⟩ :: rest'').filterMap
                              projectInvHomCfg with
                        | nil => exact absurd hm hneM
                        | cons y ys =>
                          have hy : y = ⟨p, bufWord (bufTail pos) ++ homWord w xs,
                            γ ++ stkRest⟩ := by
                            simpa [hm] using hhdM
                          subst hy
                          have hemp_f : (γ ++ stkRest).isEmpty = false :=
                            List.isEmpty_eq_false_iff.2 hne_stk1
                          have hne_l : (bufWord (bufTail pos) ++ homWord w xs).length ≠
                              (homWord w (j :: xs)).length := by
                            rw [hwi_eq]; simp
                          rw [hm] at hlift
                          rw [liftInvHomConfigs_ne_len_none _ _ _ _ _ _ hne_l hhom_ne, hsplit_eq]
                          simp [hemp_f, fetchConfigs_nil, ← hlift, markStack_cons, pos]
              · -- Entered `.fetch q (some j)` with `w j = []`!
                simp only [Finset.mem_singleton, Prod.mk.injEq] at htr
                rcases htr with ⟨hs₁, hγ₁⟩
                subst hs₁ hγ₁
                have hwj : w j = [] := List.eq_nil_of_length_eq_zero (by omega)
                have hc₁_eq : (⟨.fetch q (some j), xs,
                  [.sym A stkRest.isEmpty] ++ markStack stkRest⟩ :
                    PDA.Config (InvHomState Q w) (Fin m) (InvHomStack Γ)) =
                    ⟨.fetch q (some j), xs, markStack (A :: stkRest)⟩ := by
                  rw [markStack_cons]; rfl
                rcases invHom_fetch_unique M w _ hne1 q (some j) xs (A :: stkRest) s_end
                    (List.cons_ne_nil _ _) hc₁_eq hlast1 hchain.2 with
                  ⟨zeros', i, hi, x', tail, hxs_eq, hhz', hnd_pref', hl_fetch, hne_c, hch_c,
                    hlast_c⟩
                let zeros := j :: zeros'
                set pos : BufPos w := ⟨i, ⟨0, hi⟩⟩
                have hx_eq : j :: xs = zeros ++ i :: x' := by rw [hxs_eq]; rfl
                have hhz : homWord w zeros = [] := by simp [zeros, homWord_cons, hwj, hhz']
                have hhom_ne : homWord w (j :: xs) ≠ [] := by
                  rw [hx_eq, homWord_append, hhz, List.nil_append, homWord_cons]
                  intro h0
                  have := (List.append_eq_nil_iff.1 h0).1
                  exact absurd (List.length_eq_zero_iff.2 this) (by omega)
                have hsplit_parts := splitFirstNonempty_eq_of_eq w hx_eq hhz hi hhom_ne
                have hwi_eq : homWord w (j :: xs) =
                    bufHead pos :: (bufWord (bufTail pos) ++ homWord w x') := by
                  rw [hx_eq, homWord_append, hhz, List.nil_append, homWord_cons]
                  have hbw : bufWord (some pos) = w i := bufWord_zero i hi
                  rw [← hbw, bufWord_some, List.cons_append]
                cases tail with
                | nil =>
                  simp only [List.getLast_singleton] at hlast_c
                  have hstk : markStack (A :: stkRest) = [] := congrArg PDA.Config.stack hlast_c
                  have := length_markStack (A :: stkRest)
                  rw [hstk] at this; simp at this
                | cons c₂ rest'' =>
                  rw [List.isChain_cons_cons] at hch_c
                  have hne2 : c₂ :: rest'' ≠ [] := List.cons_ne_nil _ _
                  have hlast2 : (c₂ :: rest'').getLast hne2 = ⟨s_end, [], []⟩ := by
                    simpa [List.getLast_cons hne2] using hlast_c
                  have hstep2 := hch_c.1
                  rw [markStack_cons] at hstep2
                  cases hstep2 with
                  | sym htr2 => simp [invHomPDA_transition_consume_some] at htr2
                  | @eps _ s₂ _ _ _ γ₂ htr2 =>
                    rw [invHomPDA_transition_consume_none, mem_simTargets_iff] at htr2
                    rcases htr2 with ⟨⟨p, γ⟩, hMtr, hfilt, hEq⟩
                    have hstepM : M.Step ⟨q, homWord w (j :: xs), A :: stkRest⟩
                        ⟨p, bufWord (bufTail pos) ++ homWord w x', γ ++ stkRest⟩ := by
                      rw [hwi_eq]; exact .sym hMtr
                    have hfc_eq : (⟨.fetch q (some j), xs,
                          [.sym A stkRest.isEmpty] ++ markStack stkRest⟩ :: rest') =
                        fetchConfigs (w := w) q (markStack (A :: stkRest)) i hi x' last zeros ++
                          (⟨s₂, x', γ₂ ++ markStack stkRest⟩ :: rest'') := by
                      rw [hl_fetch]
                      simp [zeros, fetchConfigs_cons, hxs_eq]
                    have hfc_fm := fetchConfigs_filterMap (w := w) q (markStack (A :: stkRest))
                      i hi x' last zeros
                    cases hbot : stkRest.isEmpty && γ.isEmpty with
                    | true =>
                      simp only [hbot, ↓reduceIte, Prod.mk.injEq] at hEq
                      simp only [hbot, Bool.not_true, Bool.false_or,
                        Option.isNone_iff_eq_none] at hfilt
                      rcases hEq with ⟨hs₂, hγ₂⟩
                      subst hs₂ hγ₂
                      simp only [Bool.and_eq_true, List.isEmpty_iff] at hbot
                      rcases hbot with ⟨hstk_nil, hγ_nil⟩
                      subst hstk_nil hγ_nil
                      simp only [List.isEmpty_nil] at hlast2 hch_c hfc_eq ⊢
                      rcases drain_run_unique M w _ hne2 p (some i) x' s_end
                          (by simp [markStack_nil]) hlast2 hch_c.2 with ⟨hnd_x', hhom_x', hdeq⟩
                      rcases drainConfigs_getLast (Γ := Γ) (w := w) p (some i) x' with ⟨last', hdl⟩
                      have hsend : s_end = .drain p last' := by
                        have h2 : (drainConfigs (Γ := Γ) (w := w) p (some i) x').getLast
                            (drainConfigs_ne_nil p (some i) x') =
                            (⟨.drain p (some i), x', [.done] ++ markStack []⟩ :: rest'').getLast
                              hne2 := by
                          congr 1; exact hdeq.symm
                        rw [hdl, hlast2] at h2
                        exact (congrArg PDA.Config.state h2).symm
                      have hnd_full : IsNonDecFrom last (j :: xs) := by
                        rw [hx_eq]
                        exact isNonDecFrom_append_combine ⟨hle, hnd_pref'⟩ hnd_x'
                      have hfm_eq : (⟨.sim q last none, j :: xs, markStack [A]⟩ ::
                          ⟨.fetch q (some j), xs, [.sym A true] ++ markStack []⟩ :: rest').filterMap
                            projectInvHomCfg =
                          [⟨q, homWord w (j :: xs), [A]⟩, ⟨p, [], []⟩] := by
                        rw [hfc_eq, hdeq, List.filterMap_cons, projectInvHomCfg_sim,
                          unmarkStack_markStack, List.filterMap_append, hfc_fm,
                          drainConfigs_filterMap, List.nil_append]
                        rfl
                      refine ⟨p, last', hsend, hnd_full,
                        by rw [hfm_eq]; exact List.cons_ne_nil _ _,
                        by simp only [hfm_eq]; rfl, by simp only [hfm_eq]; rfl, ?_, ?_⟩
                      · rw [hfm_eq, List.isChain_cons_cons]
                        refine ⟨?_, List.isChain_singleton _⟩
                        simpa [hfilt, bufWord_none, hhom_x'] using hstepM
                      · rw [hfm_eq, hfc_eq, hdeq]
                        have hne_l : ([] : List α).length ≠ (homWord w (j :: xs)).length := by
                          rw [hwi_eq]; simp
                        rw [liftInvHomConfigs_ne_len_none _ _ _ _ _ _ hne_l hhom_ne]
                        rcases hsp : splitFirstNonempty w (j :: xs) hhom_ne with
                          ⟨z', i', x'', _, _, hi'⟩
                        have hsp_all := hsplit_parts
                        dsimp only at hsp_all
                        rw [hsp] at hsp_all
                        rcases hsp_all with ⟨hsp1, hsp2, hsp3⟩
                        subst hsp1 hsp2 hsp3
                        simp
                    | false =>
                      simp only [hbot, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq
                      rcases hEq with ⟨hs₂, hγ₂⟩
                      subst hs₂ hγ₂
                      have hne_stk1 : γ ++ stkRest ≠ [] := by
                        intro h; rcases List.append_eq_nil_iff.1 h with ⟨hγ, hs⟩; simp [hγ,
                          hs] at hbot
                      have hstk_eq : pushStack stkRest.isEmpty γ ++ markStack stkRest =
                          markStack (γ ++ stkRest) := pushStack_append_markStack γ stkRest
                      have hlen2 : (⟨.sim p (some i) (bufTail pos), x',
                          pushStack stkRest.isEmpty γ ++ markStack stkRest⟩
                            :: rest'').length < n := by
                        have hlen_fc := congrArg List.length hfc_eq
                        simp only [List.length_cons, List.length_append] at hlen hlen_fc ⊢
                        omega
                      rcases ih _ hlen2 _ hne2 p (some i) (bufTail pos) x' (γ ++ stkRest) s_end
                          le_rfl hne_stk1 (by simp [hstk_eq]) hlast2 hch_c.2 with
                        ⟨q_end, last', hsend, hnd_x', hneM, hhdM, hltM, hchM, hlift⟩
                      have hnd_full : IsNonDecFrom last (j :: xs) := by
                        rw [hx_eq]
                        exact isNonDecFrom_append_combine ⟨hle, hnd_pref'⟩ hnd_x'
                      have hfm_cons : (⟨.sim q last none, j :: xs, markStack (A :: stkRest)⟩ ::
                          ⟨.fetch q (some j), xs,
                            [.sym A stkRest.isEmpty] ++ markStack stkRest⟩ :: rest').filterMap
                              projectInvHomCfg =
                          ⟨q, homWord w (j :: xs), A :: stkRest⟩ ::
                            (⟨.sim p (some i) (bufTail pos), x',
                              pushStack stkRest.isEmpty γ ++ markStack stkRest⟩ :: rest'').filterMap
                                projectInvHomCfg := by
                        rw [hfc_eq, List.filterMap_cons, projectInvHomCfg_sim,
                          unmarkStack_markStack, List.filterMap_append, hfc_fm, List.nil_append]
                        rfl
                      refine ⟨q_end, last', hsend, hnd_full,
                        by rw [hfm_cons]; exact List.cons_ne_nil _ _,
                        by simp only [hfm_cons]; rfl,
                        by simp only [hfm_cons, List.getLast_cons hneM, hltM], ?_, ?_⟩
                      · rw [hfm_cons]
                        cases hm : (⟨.sim p (some i) (bufTail pos), x',
                            pushStack stkRest.isEmpty γ ++ markStack stkRest⟩ :: rest'').filterMap
                              projectInvHomCfg with
                        | nil => exact absurd hm hneM
                        | cons y ys =>
                          have hy : y = ⟨p, bufWord (bufTail pos) ++ homWord w x',
                            γ ++ stkRest⟩ := by
                            simpa [hm] using hhdM
                          rw [List.isChain_cons_cons]
                          exact ⟨hy ▸ hstepM, hm ▸ hchM⟩
                      · rw [hfm_cons, hfc_eq]
                        cases hm : (⟨.sim p (some i) (bufTail pos), x',
                            pushStack stkRest.isEmpty γ ++ markStack stkRest⟩ :: rest'').filterMap
                              projectInvHomCfg with
                        | nil => exact absurd hm hneM
                        | cons y ys =>
                          have hy : y = ⟨p, bufWord (bufTail pos) ++ homWord w x',
                            γ ++ stkRest⟩ := by
                            simpa [hm] using hhdM
                          subst hy
                          have hemp_f : (γ ++ stkRest).isEmpty = false :=
                            List.isEmpty_eq_false_iff.2 hne_stk1
                          have hne_l : (bufWord (bufTail pos) ++ homWord w x').length ≠
                              (homWord w (j :: xs)).length := by
                            rw [hwi_eq]; simp
                          rw [hm] at hlift
                          rw [liftInvHomConfigs_ne_len_none _ _ _ _ _ _ hne_l hhom_ne]
                          rcases hsp : splitFirstNonempty w (j :: xs) hhom_ne with
                            ⟨z', i', x'', _, _, hi'⟩
                          have hsp_all := hsplit_parts
                          dsimp only at hsp_all
                          rw [hsp] at hsp_all
                          rcases hsp_all with ⟨hsp1, hsp2, hsp3⟩
                          subst hsp1 hsp2 hsp3
                          simp [hemp_f, ← hlift, pos]
              · simp at htr

/-! ### Main results for `Lemma \ref{lemma:inverseHomomorphism}` -/

private lemma acceptingRun_eq_of_configs {Q α Γ : Type*} {M : PDA Q α Γ} {w : List α}
    {r₁ r₂ : M.AcceptingRun w} (h : r₁.run.configs = r₂.run.configs) : r₁ = r₂ := by
  have hq : r₁.endState = r₂.endState := by
    have hlast : r₁.run.configs.getLast r₁.run.ne_nil = r₂.run.configs.getLast r₂.run.ne_nil := by
      congr 1
    rw [r₁.run.last_eq, r₂.run.last_eq] at hlast
    exact congrArg PDA.Config.state hlast
  cases r₁ with
  | mk q₁ run₁ =>
    cases r₂ with
    | mk q₂ run₂ =>
      simp only at hq h
      subst hq
      congr 1
      exact PDA.Run.ext h

/-- `Lemma \ref{lemma:inverseHomomorphism}` (bullet 2, bijection, `main.tex:645–649`): for each
`x ∈ a₁* ⋯ aₘ*`, there is a canonical bijection (`Equiv`) between accepting computations of
`invHomPDA M w` on `x` and accepting computations of `M` on `h(x)`. -/
def invHomPDA_acceptingRunEquiv {Q α Γ : Type} {m : ℕ} [DecidableEq Q] [DecidableEq Γ]
    (M : PDA Q α Γ) (w : Fin m → List α) {x : List (Fin m)}
    (hx : x ∈ letterBoundedLang (List.finRange m)) :
    (invHomPDA M w).AcceptingRun x ≃ M.AcceptingRun (homWord w x) where
  toFun r :=
    let h := invHom_run_eq_lift M w r.run.configs.length r.run.configs r.run.ne_nil
      M.start none none x [M.bottom] r.endState le_rfl (List.cons_ne_nil _ _)
      r.run.head_eq r.run.last_eq r.run.chain_step
    let q_end :=
      match r.endState with
      | .drain q _ => q
      | _ => M.start
    have hq : ∀ q' last', r.endState = .drain q' last' → q_end = q' := by
      intro q' last' heq; simp [q_end, heq]
    ⟨q_end,
      ⟨r.run.configs.filterMap projectInvHomCfg,
        (by rcases h with ⟨q', l', hs, _, hne, _⟩; exact hne),
        (by rcases h with ⟨q', l', hs, _, _, hhd, _⟩; exact hhd),
        (by rcases h with ⟨q', l', hs, _, _, _, hlt, _⟩; rw [hq q' l' hs]; exact hlt),
        (by rcases h with ⟨q', l', hs, _, _, _, _, hch, _⟩; exact hch)⟩⟩
  invFun r :=
    let hnd : IsNonDecFrom none x := (isNonDecFrom_iff_mem_letterBoundedLang x).2 hx
    let h := liftInvHomConfigs_spec M w r.run.configs r.run.ne_nil
      M.start none none x [M.bottom] r.endState (List.cons_ne_nil _ _) hnd
      r.run.head_eq r.run.last_eq r.run.chain_step
    let l' := liftInvHomConfigs w r.run.configs none none x
    have hne' : l' ≠ [] := h.1
    ⟨(l'.getLast hne').state,
      ⟨l', hne', h.2.1,
        (by rcases h.2.2.1 with ⟨last', hlt⟩; rw [hlt]),
        h.2.2.2.1⟩⟩
  left_inv r := by
    refine acceptingRun_eq_of_configs ?_
    have h := invHom_run_eq_lift M w r.run.configs.length r.run.configs r.run.ne_nil
      M.start none none x [M.bottom] r.endState le_rfl (List.cons_ne_nil _ _)
      r.run.head_eq r.run.last_eq r.run.chain_step
    rcases h with ⟨_, _, _, _, _, _, _, _, hlift⟩
    exact hlift.symm
  right_inv r := by
    refine acceptingRun_eq_of_configs ?_
    have hnd : IsNonDecFrom none x := (isNonDecFrom_iff_mem_letterBoundedLang x).2 hx
    have h := liftInvHomConfigs_spec M w r.run.configs r.run.ne_nil
      M.start none none x [M.bottom] r.endState (List.cons_ne_nil _ _) hnd
      r.run.head_eq r.run.last_eq r.run.chain_step
    exact h.2.2.2.2.1

/-- The bijection `invHomPDA_acceptingRunEquiv` preserves the exact number of turns
(`Lemma \ref{lemma:inverseHomomorphism}`, bullet 2, `main.tex:647–649`). -/
theorem invHomPDA_acceptingRunEquiv_numTurns {Q α Γ : Type} {m : ℕ}
    [DecidableEq Q] [DecidableEq Γ] (M : PDA Q α Γ) (w : Fin m → List α) {x : List (Fin m)}
    (hx : x ∈ letterBoundedLang (List.finRange m)) (r : (invHomPDA M w).AcceptingRun x) :
    (invHomPDA_acceptingRunEquiv M w hx r).numTurns = r.numTurns := by
  let rM := invHomPDA_acceptingRunEquiv M w hx r
  have hr : (invHomPDA_acceptingRunEquiv M w hx).symm rM = r :=
    (invHomPDA_acceptingRunEquiv M w hx).symm_apply_apply r
  change rM.numTurns = r.numTurns
  rw [← hr]
  have hnd : IsNonDecFrom none x := (isNonDecFrom_iff_mem_letterBoundedLang x).2 hx
  have hspec := liftInvHomConfigs_spec M w rM.run.configs rM.run.ne_nil
    M.start none none x [M.bottom] rM.endState (List.cons_ne_nil _ _) hnd
    rM.run.head_eq rM.run.last_eq rM.run.chain_step
  rcases hspec with ⟨hne', hhd', _, _, _, hph'⟩
  rw [PDA.AcceptingRun.numTurns_eq, PDA.Run.numTurns_eq, PDA.Run.heights_eq,
    PDA.AcceptingRun.numTurns_eq, PDA.Run.numTurns_eq, PDA.Run.heights_eq]
  change countTurns (rM.run.configs.map fun c ↦ c.stack.length) =
    countTurns ((liftInvHomConfigs w rM.run.configs none none x).map fun c ↦ c.stack.length)
  cases hc : rM.run.configs with
  | nil => exact absurd hc rM.run.ne_nil
  | cons a as =>
    have ha : a = M.initial (homWord w x) := by simpa [hc] using rM.run.head_eq
    cases hc' : liftInvHomConfigs w (a :: as) none none x with
    | nil => exact absurd (hc ▸ hc') hne'
    | cons b bs =>
      have hb : b = ⟨.sim M.start none none, x, markStack [M.bottom]⟩ := by
        simpa [hc, hc'] using hhd'
      have ha_len : a.stack.length = 1 := by simp [ha, PDA.initial_eq]
      have hb_len : b.stack.length = 1 := by simp [hb, markStack_singleton]
      simp only [List.map_cons, ha_len, hb_len]
      refine (countTurns_eq_of_phaseCountAux_cons fun ph h₀ ↦ ?_).symm
      simpa [hc, hc', ha_len, hb_len] using hph' ph h₀

/-- The language accepted by `invHomPDA M w` is exactly `invHomLang w M.language`
(`Lemma \ref{lemma:inverseHomomorphism}`, `main.tex:641–655`). -/
theorem invHomPDA_language {Q α Γ : Type} {m : ℕ} [DecidableEq Q] [DecidableEq Γ]
    (M : PDA Q α Γ) (w : Fin m → List α) :
    (invHomPDA M w).language = invHomLang w M.language := by
  ext x
  rw [PDA.mem_language_iff, mem_invHomLang_iff, PDA.mem_language_iff]
  constructor
  · rintro ⟨r⟩
    have h := invHom_run_eq_lift M w r.run.configs.length r.run.configs r.run.ne_nil
      M.start none none x [M.bottom] r.endState le_rfl (List.cons_ne_nil _ _)
      r.run.head_eq r.run.last_eq r.run.chain_step
    have hx : x ∈ letterBoundedLang (List.finRange m) :=
      (isNonDecFrom_iff_mem_letterBoundedLang x).1 h.choose_spec.choose_spec.2.1
    exact ⟨⟨invHomPDA_acceptingRunEquiv M w hx r⟩, hx⟩
  · rintro ⟨⟨rM⟩, hx⟩
    exact ⟨(invHomPDA_acceptingRunEquiv M w hx).symm rM⟩

/-- `Lemma \ref{lemma:inverseHomomorphism}` (bullet 2, turn-count equivalence, `main.tex:648–649`):
for `x ∈ a₁* ⋯ aₘ*` and `k : ℕ`, `invHomPDA M w` has an accepting computation on `x` making `k`
turns iff `M` has an accepting computation on `h(x)` making `k` turns. -/
theorem lemma_inverseHomomorphism_turns {Q α Γ : Type} {m : ℕ} [DecidableEq Q] [DecidableEq Γ]
    (M : PDA Q α Γ) (w : Fin m → List α) {x : List (Fin m)}
    (hx : x ∈ letterBoundedLang (List.finRange m)) (k : ℕ) :
    (∃ r : (invHomPDA M w).AcceptingRun x, r.numTurns = k) ↔
      ∃ r : M.AcceptingRun (homWord w x), r.numTurns = k := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨invHomPDA_acceptingRunEquiv M w hx r, invHomPDA_acceptingRunEquiv_numTurns M w hx r⟩
  · rintro ⟨rM, rfl⟩
    let r := (invHomPDA_acceptingRunEquiv M w hx).symm rM
    refine ⟨r, ?_⟩
    have h := invHomPDA_acceptingRunEquiv_numTurns M w hx r
    simpa [r] using h.symm

/-- `Lemma \ref{lemma:inverseHomomorphism}` (bullet 3, `main.tex:650–651`): for each `x ∈ L_h`
and `k : ℕ`, `invHomPDA M w` accepts `x` in `k` turns iff `M` accepts `h(x)` in `k` turns. -/
theorem lemma_inverseHomomorphism_acceptsInTurns {Q α Γ : Type} {m : ℕ}
    [DecidableEq Q] [DecidableEq Γ] (M : PDA Q α Γ) (w : Fin m → List α) {x : List (Fin m)}
    (hx : x ∈ invHomLang w M.language) (k : ℕ) :
    (invHomPDA M w).AcceptsInTurns x k ↔ M.AcceptsInTurns (homWord w x) k := by
  have hx' : x ∈ letterBoundedLang (List.finRange m) := ((mem_invHomLang_iff w M.language x).1 hx).2
  rw [PDA.acceptsInTurns_iff, PDA.acceptsInTurns_iff]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨invHomPDA_acceptingRunEquiv M w hx' r,
      (invHomPDA_acceptingRunEquiv_numTurns M w hx' r).symm ▸ hr⟩
  · rintro ⟨rM, hrM⟩
    refine ⟨(invHomPDA_acceptingRunEquiv M w hx').symm rM, ?_⟩
    have h := invHomPDA_acceptingRunEquiv_numTurns M w hx'
      ((invHomPDA_acceptingRunEquiv M w hx').symm rM)
    rw [Equiv.apply_symm_apply] at h
    omega

/-- For `x ∈ L_h`, `minTurnsWord` is preserved identically by `invHomPDA M w` (`main.tex:795`). -/
theorem invHomPDA_minTurnsWord {Q α Γ : Type} {m : ℕ} [DecidableEq Q] [DecidableEq Γ]
    (M : PDA Q α Γ) (w : Fin m → List α) {x : List (Fin m)}
    (hx : x ∈ invHomLang w M.language) :
    (invHomPDA M w).minTurnsWord x = M.minTurnsWord (homWord w x) := by
  have hx_lang : x ∈ (invHomPDA M w).language := by rw [invHomPDA_language]; exact hx
  have hM_lang : homWord w x ∈ M.language := ((mem_invHomLang_iff w M.language x).1 hx).1
  rcases PDA.minTurnsWord_spec hx_lang with ⟨r₁, hr₁⟩
  rcases PDA.minTurnsWord_spec hM_lang with ⟨r₂, hr₂⟩
  apply le_antisymm
  · have h1 := (lemma_inverseHomomorphism_acceptsInTurns M w hx (M.minTurnsWord (homWord w x))).2
      ((PDA.acceptsInTurns_iff _ _ _).2 ⟨r₂, hr₂.le⟩)
    rcases (PDA.acceptsInTurns_iff _ _ _).1 h1 with ⟨r, hr⟩
    exact (PDA.minTurnsWord_le r).trans hr
  · have h2 := (lemma_inverseHomomorphism_acceptsInTurns M w hx ((invHomPDA M w).minTurnsWord x)).1
      ((PDA.acceptsInTurns_iff _ _ _).2 ⟨r₁, hr₁.le⟩)
    rcases (PDA.acceptsInTurns_iff _ _ _).1 h2 with ⟨r, hr⟩
    exact (PDA.minTurnsWord_le r).trans hr

/-- When `L(M) ⊆ w₁* ⋯ wₘ*`, `invHomPDA M w` accepts in `k` turns iff `M` accepts in `k` turns. -/
theorem invHomPDA_acceptsInTurnBound_const {Q α Γ : Type} {m : ℕ}
    [DecidableEq Q] [DecidableEq Γ] (M : PDA Q α Γ) (w : Fin m → List α)
    (hwb : M.language ≤ wordBoundedLang (List.ofFn w)) (k : ℕ) :
    (invHomPDA M w).AcceptsInTurnBound (fun _ ↦ k) ↔ M.AcceptsInTurnBound (fun _ ↦ k) := by
  rw [PDA.acceptsInTurnBound_iff, PDA.acceptsInTurnBound_iff]
  constructor
  · intro h u hu
    have huwb : u ∈ wordBoundedLang (List.ofFn w) := hwb hu
    rw [mem_wordBoundedLang_iff] at huwb
    rcases huwb with ⟨e, rfl⟩
    let e' : Fin m → ℕ := fun i ↦ e (i.cast (List.length_ofFn).symm)
    let x := letterWord (List.finRange m) (e' ∘ Fin.cast (List.length_finRange))
    have hhom : homWord w x =
        (List.ofFn fun i : Fin (List.ofFn w).length ↦
          (List.replicate (e i) ((List.ofFn w).get i)).flatten).flatten := by
      rw [homWord_letterWord_finRange]
      congr 1
      refine List.ext_get (by simp) fun i hi₁ hi₂ ↦ ?_
      simp [e']
    have hx : x ∈ invHomLang w M.language :=
      (mem_invHomLang_iff w M.language x).2
        ⟨hhom.symm ▸ hu, (mem_letterBoundedLang_iff _ _).2 ⟨_, rfl⟩⟩
    have hx_lang : x ∈ (invHomPDA M w).language := by rw [invHomPDA_language]; exact hx
    exact hhom ▸ (lemma_inverseHomomorphism_acceptsInTurns M w hx k).1 (h x hx_lang)
  · intro h x hx
    rw [invHomPDA_language] at hx
    exact (lemma_inverseHomomorphism_acceptsInTurns M w hx k).2
      (h (homWord w x) ((mem_invHomLang_iff w M.language x).1 hx).1)

/-- When `L(M) ⊆ w₁* ⋯ wₘ*`, `invHomPDA M w` accepts in finitely many turns iff `M` does. -/
theorem invHomPDA_acceptsInFiniteTurns {Q α Γ : Type} {m : ℕ} [DecidableEq Q] [DecidableEq Γ]
    (M : PDA Q α Γ) (w : Fin m → List α) (hwb : M.language ≤ wordBoundedLang (List.ofFn w)) :
    (invHomPDA M w).AcceptsInFiniteTurns ↔ M.AcceptsInFiniteTurns := by
  rw [PDA.acceptsInFiniteTurns_iff, PDA.acceptsInFiniteTurns_iff]
  exact exists_congr fun k ↦ invHomPDA_acceptsInTurnBound_const M w hwb k

end Papers.arxiv_2608_24259
