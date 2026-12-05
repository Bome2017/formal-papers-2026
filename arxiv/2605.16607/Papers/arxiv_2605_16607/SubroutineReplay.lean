module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Dobák, Eion Mulrenin, "Recursive
   upper bounds for the vertex online Ramsey game with applications to hypergraph Ramsey
   numbers", arXiv:2605.16607, https://arxiv.org/abs/2605.16607. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16607.SubroutineStrategy

/-!
# Auxiliary Sub-Game Replay and Query-Length Bounds

Auxiliary sub-game replay theorems for Builder's recursive subroutine strategy in
`arXiv:2605.16607`, verified under standard Lean axioms: initial active-set prefix structure,
exact simulation of `B_sub` against `auxSubPainter`, and per-round `< m` / `≤ m` query bounds.

## Source correspondence

Corresponds to the round-by-round replay of $B_{\mathrm{sub}}$ against $\Delta_j$ and the
subroutine termination bounds in Section 2 of `paper.tex`
(`arXiv:2605.16607`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_16607

/-- Initial prefix of `st.active` and `st.subPast` for `2 ≤ k` and `k - 1 ≤ past.length`. -/
theorem subroutineFinalState_range_prefix {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    {past : List (List (Finset ℕ × κ))} (hp : k - 1 ≤ past.length)
    (edges₀ : List (Finset ℕ × κ)) :
    let st := subroutineFinalState k t P B_sub past edges₀
    List.range (k - 1) <+: st.active ∧ List.replicate (k - 2) [] <+: st.subPast := by
  set st := subroutineFinalState k t P B_sub past edges₀
  have hst : subroutineFinalState k t P B_sub past edges₀ = st := rfl
  have hsp_k2 : st.won = true → k - 2 ≤ st.subPast.length := fun hwon ↦ by
    have hw := subroutineFinalState_of_won hk t P B_sub hp edges₀ hwon
    dsimp only at hw; rw [hst] at hw; obtain ⟨_, _, hptr, _⟩ := hw
    by_contra hlt
    exact hptr.nonempty.2 (Finset.VertexOnlineRound.eq_stop_of_lt (by omega) _)
  have hpick : ∀ {f : ℕ}, f < k - 1 → st.active.take f = List.range f →
      st.subPast.take f = List.replicate f [] → f ≤ st.subPast.length →
      ∃ hfa : f < st.active.length, st.active[f]'hfa = f := fun {f} hfk ha hs hf_sp ↦ by
    have hf_act : f < st.active.length := by
      cases hwon : st.won
      · have hn := subroutineFinalState_of_not_won hk t P B_sub hp edges₀ hwon
        dsimp only at hn; rw [hst] at hn
        by_contra hge
        have hlen_eq : st.active.length = f := by have := hn.1; omega
        have hsp_len : st.subPast.length = f := by rw [hn.1, hlen_eq]
        have hnone := hn.2.1
        rw [hn.2.2.1, ← List.take_of_length_le (le_of_eq hlen_eq), ha,
          ← List.take_of_length_le (le_of_eq hsp_len), hs,
          show (List.replicate f ([] : List (Finset ℕ × κ))).flatten = [] by simp,
          List.map_nil, nextActiveVertex?_range_of_lt past hfk (by omega)] at hnone
        simp at hnone
      · have hw := subroutineFinalState_of_won hk t P B_sub hp edges₀ hwon
        dsimp only at hw; rw [hst] at hw
        have := hw.1; have := hsp_k2 hwon; omega
    have hsel : nextActiveVertex? k past (st.active.take f)
        ((st.subPast.take f).flatten.map Prod.snd) = some st.active[f] :=
      subroutineFinalState_nextActiveVertex_at hk t P B_sub hp edges₀ hf_act
    rw [ha, hs, show (List.replicate f ([] : List (Finset ℕ × κ))).flatten = [] by simp,
      List.map_nil] at hsel
    exact ⟨hf_act, Option.some.inj (hsel.symm.trans (nextActiveVertex?_range_of_lt past hfk
      (by omega)))⟩
  have hstep : ∀ f ≤ k - 2, f ≤ st.subPast.length ∧
      st.active.take f = List.range f ∧ st.subPast.take f = List.replicate f [] := by
    intro f hf; induction f with
    | zero => simp
    | succ f ih =>
      obtain ⟨hf_sp, hact_f, hsp_f⟩ := ih (by omega)
      obtain ⟨hf_act, hval⟩ := hpick (by omega) hact_f hsp_f hf_sp
      have hf1_sp : f + 1 ≤ st.subPast.length := by
        cases hwon : st.won
        · have hn := subroutineFinalState_of_not_won hk t P B_sub hp edges₀ hwon
          dsimp only at hn; rw [hst] at hn; rw [hn.1]; exact hf_act
        · have := hsp_k2 hwon; omega
      have htr : IsSubRoundTranscript (B_sub (st.subPast.take f)) st.subPast[f] :=
        subroutineFinalState_subRoundTranscript hk t P B_sub hp edges₀ hf1_sp
      have hnil := htr.eq_nil_of_lt (by rw [List.length_take_of_le hf_sp]; omega)
      refine ⟨hf1_sp, ?_, ?_⟩
      · rw [List.take_succ_eq_append_getElem hf_act, hact_f, hval, List.range_succ]
      · rw [List.take_succ_eq_append_getElem hf1_sp, hsp_f, hnil, List.replicate_succ']
  obtain ⟨hk2_sp, hact_k2, hsp_k2_eq⟩ := hstep (k - 2) le_rfl
  obtain ⟨hk2_act, hval⟩ := hpick (by omega) hact_k2 hsp_k2_eq hk2_sp
  have hact_k1 : st.active.take (k - 1) = List.range (k - 1) := by
    rw [show k - 1 = (k - 2) + 1 by omega, List.take_succ_eq_append_getElem hk2_act,
      hact_k2, hval, List.range_succ]
  exact ⟨hact_k1 ▸ List.take_prefix _ _, hsp_k2_eq ▸ List.take_prefix _ _⟩

private lemma playRound_auxSubPainter_of_transcript {h k' : ℕ} {κ : Type*} (t' : κ → ℕ)
    (d₀ : κ) {fullSubEdges : List (Finset ℕ × κ)} (hnd : (fullSubEdges.map Prod.fst).Nodup)
    {seen : Finset (Finset ℕ)} {rnd : Finset.VertexOnlineRound h k' κ seen}
    {added : List (Finset ℕ × κ)} (htr : IsSubRoundTranscript rnd added)
    (subEdges_acc cur_acc : List (Finset ℕ × κ))
    (hsub : ∀ p ∈ added, (insert h p.1, p.2) ∈ fullSubEdges)
    (hno : ¬ Finset.HasMonoClique k' t' (h + 1)
      (subEdges_acc ++ added.map (fun p ↦ (insert h p.1, p.2)))) :
    Finset.playVertexOnlineRound k' t' (auxSubPainter d₀ fullSubEdges) h rnd
        subEdges_acc cur_acc =
      (subEdges_acc ++ added.map (fun p ↦ (insert h p.1, p.2)), cur_acc ++ added, false) := by
  induction htr generalizing subEdges_acc cur_acc with
  | stop => simp
  | ask base _ _ _ _ c tail htail ih =>
    rw [Finset.playVertexOnlineRound_ask]; dsimp only
    rw [auxSubPainter_apply_of_mem d₀ hnd _ (hsub (base, c) (List.mem_cons_self ..))]
    have hno_step : ¬ Finset.HasMonoClique k' t' (h + 1) (subEdges_acc ++ [(insert h base, c)]) :=
      fun hm ↦ hno (hm.mono_edges fun x hx ↦ by
        simp only [List.map_cons, List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with hx_l | hx_r | hx_nil
        · exact Or.inl hx_l
        · exact Or.inr (Or.inl hx_r)
        · exact absurd hx_nil (by simp))
    simp only [hno_step, ↓reduceIte]
    have h_ih := ih (subEdges_acc ++ [(insert h base, c)]) (cur_acc ++ [(base, c)])
      (fun p hp ↦ hsub p (List.mem_cons_of_mem _ hp))
      (by simpa [List.map_cons, List.append_assoc] using hno)
    simpa [List.map_cons, List.append_assoc] using h_ih

private lemma playRound_auxSubPainter_prefix_of_partial {s k' : ℕ} {κ : Type*} (t' : κ → ℕ)
    (d₀ : κ) {fullSubEdges : List (Finset ℕ × κ)} (hnd : (fullSubEdges.map Prod.fst).Nodup)
    {seen : Finset (Finset ℕ)} {rnd : Finset.VertexOnlineRound s k' κ seen}
    {added : List (Finset ℕ × κ)} (hptr : IsPartialTranscript rnd added)
    (subEdges_acc cur_acc : List (Finset ℕ × κ))
    (hsub : ∀ p ∈ added, (insert s p.1, p.2) ∈ fullSubEdges)
    (hno : ∀ pfx, pfx <+: subEdges_acc ++ added.map (fun p ↦ (insert s p.1, p.2)) →
      pfx ≠ subEdges_acc ++ added.map (fun p ↦ (insert s p.1, p.2)) →
      ¬ Finset.HasMonoClique k' t' (s + 1) pfx) :
    subEdges_acc ++ added.map (fun p ↦ (insert s p.1, p.2)) <+:
      (Finset.playVertexOnlineRound k' t' (auxSubPainter d₀ fullSubEdges) s rnd
        subEdges_acc cur_acc).1 := by
  induction hptr generalizing subEdges_acc cur_acc with
  | single base _ _ _ next c =>
    rw [Finset.playVertexOnlineRound_ask]; dsimp only
    rw [auxSubPainter_apply_of_mem d₀ hnd _ (hsub (base, c) (List.mem_singleton_self _))]
    split_ifs
    · exact List.prefix_rfl
    · exact (Finset.playVertexOnlineRound_prefix k' s t' _ (next c) _ _).1
  | step base _ _ _ next c tail htail ih =>
    rw [Finset.playVertexOnlineRound_ask]; dsimp only
    rw [auxSubPainter_apply_of_mem d₀ hnd _ (hsub (base, c) (List.mem_cons_self ..))]
    have hno_step : ¬ Finset.HasMonoClique k' t' (s + 1) (subEdges_acc ++ [(insert s base, c)]) :=
      hno (subEdges_acc ++ [(insert s base, c)])
        ⟨(tail.map fun p ↦ (insert s p.1, p.2)), by simp [List.append_assoc]⟩
        (fun heq ↦ by
          have hlen := congrArg List.length heq
          simp only [List.length_append, List.map_cons, List.length_cons,
            List.length_map, List.length_nil] at hlen
          exact htail.nonempty.1 (List.eq_nil_of_length_eq_zero (by omega)))
    simp only [hno_step, ↓reduceIte]
    have h_ih := ih (subEdges_acc ++ [(insert s base, c)]) (cur_acc ++ [(base, c)])
      (fun p hp ↦ hsub p (List.mem_cons_of_mem _ hp))
      (by simpa [List.map_cons, List.append_assoc] using hno)
    simpa [List.map_cons, List.append_assoc] using h_ih

private lemma playAux_auxSubPainter_replay {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t t' : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    {past : List (List (Finset ℕ × κ))} (hp : k - 1 ≤ past.length)
    (edges₀ : List (Finset ℕ × κ)) (d₀ : κ) :
    let st := subroutineFinalState k t P B_sub past edges₀
    ∀ (h : ℕ) (_hh : h ≤ st.subPast.length) (N : ℕ) (_hN : h ≤ N),
      (∀ h' < h, ¬ Finset.HasMonoClique (k - 1) t' (h' + 1)
        (subPastToSubEdges (st.subPast.take (h' + 1)))) →
      Finset.playVertexOnlineAux (k - 1) t' B_sub (auxSubPainter d₀ st.subEdges) N [] [] =
        Finset.playVertexOnlineAux (k - 1) t' B_sub (auxSubPainter d₀ st.subEdges) (N - h)
          (st.subPast.take h) (subPastToSubEdges (st.subPast.take h)) := by
  have hse_nd := (subroutineFinalState_subEdges_props hk t P B_sub hp edges₀).1
  intro st h
  have hse_pfx : subPastToSubEdges st.subPast <+: st.subEdges := by
    cases hwon : st.won
    · rw [(subroutineFinalState_of_not_won hk t P B_sub hp edges₀ hwon).2.2.2]
    · obtain ⟨_, _, _, hse_eq⟩ := subroutineFinalState_of_won hk t P B_sub hp edges₀ hwon
      rw [hse_eq]; exact List.prefix_append _ _
  induction h with
  | zero => intro _ _ _ _; simp
  | succ h ih =>
    intro hh N hN hno_all
    rw [ih (Nat.le_of_succ_le hh) N (Nat.le_of_succ_le hN)
      fun h' hh' ↦ hno_all h' (Nat.lt_succ_of_lt hh')]
    rw [show N - h = (N - (h + 1)) + 1 by omega, Finset.playVertexOnlineAux_succ]; dsimp only
    have hlen_th : (st.subPast.take h).length = h := List.length_take_of_le (Nat.le_of_succ_le hh)
    have htake_succ : st.subPast.take (h + 1) = st.subPast.take h ++ [st.subPast[h]] :=
      List.take_succ_eq_append_getElem hh
    have hno_h1 := hno_all h (Nat.lt_succ_self h)
    have hno_start : ¬ Finset.HasMonoClique (k - 1) t' ((st.subPast.take h).length + 1)
        (subPastToSubEdges (st.subPast.take h)) := by
      rw [hlen_th]; intro hm; apply hno_h1; rw [htake_succ, subPastToSubEdges_append_singleton]
      exact hm.mono_edges (List.prefix_append _ _).subset
    simp only [hno_start, ↓reduceIte]
    have hsub_h : ∀ p ∈ st.subPast[h],
        (insert (st.subPast.take h).length p.1, p.2) ∈ st.subEdges :=
      fun p hp_m ↦ hse_pfx.subset ((subPastToSubEdges_take_prefix st.subPast (h + 1)).subset
        (by rw [htake_succ, subPastToSubEdges_append_singleton, List.mem_append]
            exact Or.inr (List.mem_map.mpr ⟨p, hp_m, rfl⟩)))
    have hrnd := playRound_auxSubPainter_of_transcript t' d₀ hse_nd
      (subroutineFinalState_subRoundTranscript hk t P B_sub hp edges₀ hh)
      (subPastToSubEdges (st.subPast.take h)) [] hsub_h
      (by
        have h1 : st.subPast.take (h + 1) = st.subPast.take h ++ [st.subPast[h]] := htake_succ
        rw [hlen_th]; rw [h1, subPastToSubEdges_append_singleton, hlen_th] at hno_h1
        exact hno_h1)
    rw [hrnd, List.nil_append]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← htake_succ, htake_succ, subPastToSubEdges_append_singleton]

private lemma playGame_auxSubPainter_eq_aux {k' V_sub : ℕ} (hk' : 1 ≤ k') {κ : Type*}
    {t' : κ → ℕ} (ht' : ∀ c, k' ≤ t' c) (B_sub : Finset.VertexOnlineStrategy k' κ)
    (P' : Finset.OnlinePainter κ) :
    Finset.playVertexOnlineGame k' t' B_sub P' V_sub =
      Finset.playVertexOnlineAux k' t' B_sub P' V_sub [] [] := by
  have hno_0 : ¬ Finset.HasMonoClique k' t' 0 [] := fun h ↦ by
    obtain ⟨c, S, hS0, hSc, _⟩ := Finset.hasMonoClique_iff.mp h
    have hSe : S = ∅ := Finset.subset_empty.mp (hS0.trans (by simp))
    have hc := ht' c; rw [hSe, Finset.card_empty] at hSc; have hk1 : 1 ≤ k' := hk'; omega
  rw [Finset.playVertexOnlineGame_def]; simp only [hno_0, ↓reduceIte]

private lemma playAux_subPast_lt_of_win {k V_sub m : ℕ} (hk : 2 ≤ k) {κ : Type*}
    {t t' : κ → ℕ} (ht' : ∀ c, k - 1 ≤ t' c) (P : Finset.OnlinePainter κ)
    {B_sub : Finset.VertexOnlineStrategy (k - 1) κ}
    (hWin : Finset.BuilderWinsWithin (k - 1) t' B_sub V_sub m)
    {past : List (List (Finset ℕ × κ))} (hp : k - 1 ≤ past.length) (edges₀ : List (Finset ℕ × κ))
    (d₀ : κ)
    (hno_all : ∀ h' < (subroutineFinalState k t P B_sub past edges₀).subPast.length,
      ¬ Finset.HasMonoClique (k - 1) t' (h' + 1)
        (subPastToSubEdges
          ((subroutineFinalState k t P B_sub past edges₀).subPast.take (h' + 1)))) :
    let st := subroutineFinalState k t P B_sub past edges₀
    st.subPast.length < V_sub ∧
      Finset.playVertexOnlineGame (k - 1) t' B_sub (auxSubPainter d₀ st.subEdges) V_sub =
        Finset.playVertexOnlineAux (k - 1) t' B_sub (auxSubPainter d₀ st.subEdges)
          ((V_sub - st.subPast.length - 1) + 1) st.subPast (subPastToSubEdges st.subPast) := by
  set st := subroutineFinalState k t P B_sub past edges₀
  have hP := hWin.2 (auxSubPainter d₀ st.subEdges); dsimp only at hP
  have hout := playGame_auxSubPainter_eq_aux (V_sub := V_sub) (by omega) ht' B_sub
    (auxSubPainter d₀ st.subEdges)
  have hsV : st.subPast.length < V_sub := by
    by_contra hVs; replace hVs := Nat.le_of_not_lt hVs
    have hrep := playAux_auxSubPainter_replay hk t t' P B_sub hp edges₀ d₀ V_sub hVs V_sub le_rfl
      fun h' hh' ↦ hno_all h' (lt_of_lt_of_le hh' hVs)
    rw [Nat.sub_self, Finset.playVertexOnlineAux_zero] at hrep
    rw [hrep] at hout; have hwon_f := congrArg (·.won) hout; dsimp only at hwon_f
    exact absurd hP.1 (by simp [hwon_f])
  have hrep := playAux_auxSubPainter_replay hk t t' P B_sub hp edges₀ d₀ st.subPast.length
    le_rfl V_sub (Nat.le_of_lt hsV) hno_all
  rw [List.take_of_length_le le_rfl] at hrep
  have harith : V_sub - st.subPast.length = (V_sub - st.subPast.length - 1) + 1 :=
    (Nat.sub_add_cancel (Nat.sub_pos_of_lt hsV)).symm
  rw [harith] at hrep; exact ⟨hsV, hout.trans hrep⟩

/-- Strict `< m` query bound for a completed non-winning round under `BuilderWinsWithin` for
`B_sub`. -/
theorem subroutineFinalState_cur_length_lt_of_not_won {k V_sub m : ℕ} (hk : 2 ≤ k)
    {κ : Type*} [Nonempty κ] {t t' : κ → ℕ} (ht' : ∀ c, k - 1 ≤ t' c)
    (P : Finset.OnlinePainter κ) {B_sub : Finset.VertexOnlineStrategy (k - 1) κ}
    (hWin : Finset.BuilderWinsWithin (k - 1) t' B_sub V_sub m)
    {past : List (List (Finset ℕ × κ))} (hp : k - 1 ≤ past.length)
    (edges₀ : List (Finset ℕ × κ))
    (hnwon : (subroutineFinalState k t P B_sub past edges₀).won = false)
    (hno_sub : ¬ Finset.HasMonoClique (k - 1) t'
      (subroutineFinalState k t P B_sub past edges₀).active.length
      (subroutineFinalState k t P B_sub past edges₀).subEdges) :
    (subroutineFinalState k t P B_sub past edges₀).cur.length < m := by
  have hprops := subroutineFinalState_subEdges_props hk t P B_sub hp edges₀
  set st := subroutineFinalState k t P B_sub past edges₀
  have hst : subroutineFinalState k t P B_sub past edges₀ = st := rfl
  dsimp only at hprops
  have hnw := subroutineFinalState_of_not_won hk t P B_sub hp edges₀ hnwon
  dsimp only at hnw; rw [hst] at hnw
  obtain ⟨hlen_sp, _, _, hse_eq⟩ := hnw
  let d₀ : κ := Classical.arbitrary κ
  have hP := hWin.2 (auxSubPainter d₀ st.subEdges); dsimp only at hP
  obtain ⟨_, hout⟩ := playAux_subPast_lt_of_win hk ht' P hWin hp edges₀ d₀
    fun h' hh' hm ↦ hno_sub (hse_eq ▸ (hm.mono_verts (by rw [← hlen_sp]; exact hh')).mono_edges
      (subPastToSubEdges_take_prefix st.subPast (h' + 1)).subset)
  rw [Finset.playVertexOnlineAux_succ] at hout; dsimp only at hout
  have hno_F1 : ¬ Finset.HasMonoClique (k - 1) t' (st.subPast.length + 1)
      (subPastToSubEdges st.subPast) := by
    rw [← hse_eq]
    exact fun hm ↦ hno_sub (hlen_sp ▸ Finset.hasMonoClique_of_subset_range
      (by omega) ht' (fun p hp_m ↦ hlen_sp ▸ (hprops.2.1 p hp_m).1) hm)
  have hk1_act : k - 1 ≤ st.active.length := by
    have hpfx := (subroutineFinalState_range_prefix hk t P B_sub hp edges₀).1.length_le
    rw [hst] at hpfx
    rwa [List.length_range] at hpfx
  have hlt_rnd := Finset.playVertexOnlineRound_length_gt_of_ne_stop t'
    (auxSubPainter d₀ st.subEdges) (hWin.1 st.subPast (by omega)) st.subEdges []
  have hlen_le : (Finset.playVertexOnlineRound (k - 1) t' (auxSubPainter d₀ st.subEdges)
      st.subPast.length (B_sub st.subPast) st.subEdges []).1.length ≤
      (Finset.playVertexOnlineGame (k - 1) t' B_sub (auxSubPainter d₀ st.subEdges)
        V_sub).edges.length := by
    rw [hout]; split_ifs with h_abs
    · exact absurd h_abs hno_F1
    · rw [← hse_eq]
    · rw [← hse_eq]; exact (Finset.playVertexOnlineAux_edges_prefix ..).1.length_le
  rw [hprops.2.2.2.1]; exact lt_of_lt_of_le hlt_rnd (hlen_le.trans hP.2.2)

/-- `≤ m` query bound for an early-winning round (`st.won = true`) under `BuilderWinsWithin`
whenever every strict prefix of `st.subEdges` lacks a monochromatic `(k - 1)`-clique. -/
theorem subroutineFinalState_cur_length_le_of_won {k V_sub m : ℕ} (hk : 2 ≤ k)
    {κ : Type*} [Nonempty κ] {t t' : κ → ℕ} (ht' : ∀ c, k - 1 ≤ t' c)
    (P : Finset.OnlinePainter κ) {B_sub : Finset.VertexOnlineStrategy (k - 1) κ}
    (hWin : Finset.BuilderWinsWithin (k - 1) t' B_sub V_sub m)
    {past : List (List (Finset ℕ × κ))} (hp : k - 1 ≤ past.length)
    (edges₀ : List (Finset ℕ × κ))
    (hwon : (subroutineFinalState k t P B_sub past edges₀).won = true)
    (hno_strict : ∀ pfx, pfx <+: (subroutineFinalState k t P B_sub past edges₀).subEdges →
      pfx ≠ (subroutineFinalState k t P B_sub past edges₀).subEdges →
      ¬ Finset.HasMonoClique (k - 1) t'
        (subroutineFinalState k t P B_sub past edges₀).active.length pfx) :
    (subroutineFinalState k t P B_sub past edges₀).cur.length ≤ m := by
  have hprops := subroutineFinalState_subEdges_props hk t P B_sub hp edges₀
  set st := subroutineFinalState k t P B_sub past edges₀
  have hst : subroutineFinalState k t P B_sub past edges₀ = st := rfl
  dsimp only at hprops
  have hw := subroutineFinalState_of_won hk t P B_sub hp edges₀ hwon
  dsimp only at hw; rw [hst] at hw
  obtain ⟨hlen_act, added, hptr, hse_eq⟩ := hw
  let d₀ : κ := Classical.arbitrary κ
  have hP := hWin.2 (auxSubPainter d₀ st.subEdges); dsimp only at hP
  have hsp_strict : subPastToSubEdges st.subPast <+: st.subEdges ∧
      subPastToSubEdges st.subPast ≠ st.subEdges := by
    refine ⟨hse_eq ▸ List.prefix_append _ _, fun heq ↦ ?_⟩
    have hlen := congrArg List.length (heq ▸ hse_eq)
    simp only [List.length_append, List.length_map] at hlen
    exact hptr.nonempty.1 (List.eq_nil_of_length_eq_zero (by omega))
  obtain ⟨_, hout⟩ := playAux_subPast_lt_of_win hk ht' P hWin hp edges₀ d₀ fun h' hh' hm ↦ by
    have hpfx := subPastToSubEdges_take_prefix st.subPast (h' + 1)
    exact hno_strict _ (hpfx.trans hsp_strict.1)
      (fun heq ↦ hsp_strict.2 (List.IsPrefix.eq_of_length hsp_strict.1
        (le_antisymm hsp_strict.1.length_le (heq ▸ hpfx.length_le))))
      (hm.mono_verts (by rw [hlen_act]; exact Nat.le_succ_of_le hh'))
  rw [Finset.playVertexOnlineAux_succ] at hout; dsimp only at hout
  have hno_s1 : ¬ Finset.HasMonoClique (k - 1) t' (st.subPast.length + 1)
      (subPastToSubEdges st.subPast) := by
    have := hno_strict _ hsp_strict.1 hsp_strict.2; rwa [hlen_act] at this
  have hpfx_rnd := playRound_auxSubPainter_prefix_of_partial t' d₀ hprops.1 hptr
    (subPastToSubEdges st.subPast) []
    (fun p hp_m ↦ by
      rw [hse_eq, List.mem_append]; exact Or.inr (List.mem_map.mpr ⟨p, hp_m, rfl⟩))
    (fun pfx hpfx hne ↦ by rw [← hse_eq] at hpfx hne; exact hlen_act ▸ hno_strict pfx hpfx hne)
  rw [← hse_eq] at hpfx_rnd
  have hpfx_out : st.subEdges <+: (Finset.playVertexOnlineGame (k - 1) t' B_sub
      (auxSubPainter d₀ st.subEdges) V_sub).edges := by
    rw [hout]; split_ifs with h_abs
    · exact absurd h_abs hno_s1
    · exact hpfx_rnd
    · exact hpfx_rnd.trans (Finset.playVertexOnlineAux_edges_prefix ..).1
  rw [hprops.2.2.2.1]; exact hpfx_out.length_le.trans hP.2.2

end Papers.arxiv_2605_16607
