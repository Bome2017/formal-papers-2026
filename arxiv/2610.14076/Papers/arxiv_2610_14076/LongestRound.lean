module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pragyaan Gaur, "How long is a game of Uno?
   A counting law for large hands and the Wild Draw Four hoard", arXiv:2610.14076 (v1),
   https://arxiv.org/abs/2610.14076v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14076.ShortestRound
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unbounded Round Length under Official Uno Rules

Formalizes the unbounded round length result of Section 4 (`\label{sec:long}`, line 94) of
Pragyaan Gaur, *How long is a game of Uno? A counting law for large hands and the Wild Draw Four
hoard* (`arXiv:2610.14076v1`).

## Main declarations

- `official_round_length_unbounded`: under official voluntary-draw rules (`allowVoluntaryDraw =
  true`), whenever `2 ≤ N`, `1 ≤ M`, `N * M + 1 ≤ 108`, and `2 ≤ M ∨ 2 * N + 1 ≤ 108`, rounds
  have arbitrarily large non-terminal length.

## Source correspondence

- `uno.tex`, Section 4 (`\label{sec:long}`, line 94).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_14076

public section

private def defaultCard : Card := .wild

private def isSafeCard : Card → Bool
  | .coloured _ (.number _) => true | .wild => true | _ => false

private def validSafeSeq : Card → Colour → List Card → List Colour → Bool
  | _, _, [], [] => true
  | top, col, c :: cs, ch :: chs =>
      isSafeCard c && c.matches top col &&
        (match c with | .coloured cc _ => ch == cc | _ => true) &&
        validSafeSeq c ch cs chs
  | _, _, _, _ => false

private def colourBlock19 (c : Colour) : List Card :=
  [ .coloured c (.number 0),
    .coloured c (.number 1), .coloured c (.number 1), .coloured c (.number 2),
    .coloured c (.number 2), .coloured c (.number 3), .coloured c (.number 3),
    .coloured c (.number 4), .coloured c (.number 4), .coloured c (.number 5),
    .coloured c (.number 5), .coloured c (.number 6), .coloured c (.number 6),
    .coloured c (.number 7), .coloured c (.number 7), .coloured c (.number 8),
    .coloured c (.number 8), .coloured c (.number 9), .coloured c (.number 9) ]

private def safePool54 : List Card :=
  [ .wild ] ++ colourBlock19 .red ++ [ .wild ] ++ colourBlock19 .yellow ++
    [ .wild ] ++ (colourBlock19 .green).take 12 ++ [ .wild ]

private def chosenForList (prev : Colour) : List Card → List Colour
  | [] => []
  | .coloured c _ :: rest => c :: chosenForList c rest
  | .wild :: rest =>
      let ch := match rest with | .coloured c _ :: _ => c | _ => prev
      ch :: chosenForList ch rest
  | .wildDrawFour :: rest => .red :: chosenForList .red rest

private theorem chosenForList_length :
    ∀ (prev : Colour) (L : List Card), (chosenForList prev L).length = L.length
  | _, [] => rfl
  | _, c :: cs => by cases c <;> simp [chosenForList, chosenForList_length _ cs]

private theorem safePool54_le_standardDeck :
    (↑safePool54 : Multiset Card) ≤ standardDeck := by
  rw [standardDeck_def]; decide +kernel

private theorem safePool54_valid :
    ∀ n : Fin 54, 2 ≤ n.val →
      let L := safePool54.take (n.val + 1)
      let chF := chosenForList .red (L.drop 1)
      let colF := chF.getD (n.val - 1) .red
      let chR := chosenForList colF (L.reverse.drop 1)
      let colR := chR.getD (n.val - 1) .red
      validSafeSeq (L.getD 0 defaultCard) .red (L.drop 1) chF = true ∧
      validSafeSeq (L.reverse.getD 0 defaultCard) colF (L.reverse.drop 1) chR = true ∧
      validSafeSeq (L.getD 0 defaultCard) colR (L.drop 1) chF = true ∧
      colR = .red := by
  decide +kernel

private theorem validSafeSeq_getD :
    ∀ (t : Card) (col : Colour) (ps : List Card) (cs : List Colour) (j : ℕ),
      j < ps.length → cs.length = ps.length → validSafeSeq t col ps cs = true →
      isSafeCard (ps.getD j defaultCard) = true ∧
      (ps.getD j defaultCard).matches
        (if j = 0 then t else ps.getD (j - 1) defaultCard)
        (if j = 0 then col else cs.getD (j - 1) .red) = true ∧
      (∀ cc kk, ps.getD j defaultCard = .coloured cc kk → cs.getD j .red = cc)
  | _, _, [], _, j, hj, _, _ => by simp at hj
  | _, _, _ :: _, [], _, _, hcs, _ => by simp at hcs
  | _, _, p0 :: ps', c0 :: cs', 0, _, _, hv => by
      simp only [validSafeSeq, Bool.and_eq_true] at hv
      refine ⟨hv.1.1.1, hv.1.1.2, fun cc kk heq ↦ ?_⟩
      dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at heq
      rw [heq] at hv
      simp only [beq_iff_eq] at hv
      exact hv.1.2
  | _, _, p0 :: ps', c0 :: cs', j + 1, hj, hcs, hv => by
      simp only [validSafeSeq, Bool.and_eq_true] at hv
      obtain ⟨hs, hm, hcc⟩ := validSafeSeq_getD p0 c0 ps' cs' j (by simp at hj; omega)
        (by simp at hcs; omega) hv.2
      refine ⟨hs, ?_, hcc⟩; cases j <;> simpa [List.getD] using hm

private theorem all_draw_pass {N : ℕ} [NeZero N] (ow : Bool) :
    ∀ (m : ℕ), m ≤ N → ∀ (s : GameState N) (drawList : List Card),
      m ≤ drawList.length →
      s.active = ⟨0, NeZero.pos N⟩ → s.direction = .clockwise →
      s.stock ++ s.discard = drawList →
      (∀ p : Fin N, 1 ≤ (s.hands p).card) →
      ∃ s' : GameState N,
        MultiStep true ow m s s' ∧
        s'.active = ⟨m % N, Nat.mod_lt _ (NeZero.pos N)⟩ ∧ s'.direction = .clockwise ∧
        s'.topCard = s.topCard ∧ s'.activeColour = s.activeColour ∧
        s'.stock ++ s'.discard = drawList.drop m ∧
        (∀ p : Fin N, s'.hands p =
          if p.val < m then s.hands p + {drawList.getD p.val defaultCard} else s.hands p) := by
  intro m; induction m with
  | zero =>
      intro _ s drawList _ hact hdir hpile _
      exact ⟨s, MultiStep.zero s, by ext; simp [hact], hdir, rfl, rfl, hpile, fun _ ↦ by simp⟩
  | succ m ih =>
      intro hm s drawList hlen hact hdir hpile hmin1
      obtain ⟨s1, hm1, ha1, hd1, ht1, hc1, hpile1, hh1⟩ :=
        ih (by omega) s drawList (by omega) hact hdir hpile hmin1
      have hact1 : s1.active = ⟨m, by omega⟩ := by
        rw [ha1]; ext; simp [Nat.mod_eq_of_lt (by omega : m < N)]
      have hmin1_s1 : ∀ p : Fin N, 1 ≤ (s1.hands p).card := fun p ↦ by
        rw [hh1 p]; split_ifs <;> simp [hmin1 p]
      have hm_lt_len : m < drawList.length := by omega
      let d := drawList.getD m defaultCard
      have hde : drawList[m] = d := by
        simp [d, List.getElem?_eq_getElem hm_lt_len]
      have hpile_cons : s1.stock ++ s1.discard = d :: drawList.drop (m + 1) := by
        rw [hpile1, List.drop_eq_getElem_cons hm_lt_len, hde]
      have hstep : ∃ st' di', st' ++ di' = drawList.drop (m + 1) ∧
          TurnStep true ow s1
            { hands := Function.update s1.hands s1.active (s1.hands s1.active + {d})
              active := advanceSeat s1.active s1.direction 1, direction := s1.direction
              topCard := s1.topCard, activeColour := s1.activeColour,
              stock := st', discard := di' } := by
        cases hst : s1.stock with
        | cons c cs =>
            rw [hst, List.cons_append, List.cons.injEq] at hpile_cons
            rcases hpile_cons with ⟨rfl, hpile_eq⟩
            exact ⟨cs, s1.discard, hpile_eq,
              TurnStep.drawPass s1 d cs s1.discard (not_isTerminal_of_pos hmin1_s1) (Or.inl rfl)
                (by simp [hst, drawFromDeck_def])⟩
        | nil =>
            rw [hst, List.nil_append] at hpile_cons
            exact ⟨drawList.drop (m + 1), [], List.append_nil _,
              TurnStep.drawPass s1 d (drawList.drop (m + 1)) [] (not_isTerminal_of_pos hmin1_s1)
                (Or.inl rfl) (by simp [hst, hpile_cons, drawFromDeck_def])⟩
      obtain ⟨st', di', hstdi', hstep'⟩ := hstep
      let s2 : GameState N :=
        { hands := Function.update s1.hands s1.active (s1.hands s1.active + {d})
          active := advanceSeat s1.active s1.direction 1, direction := s1.direction
          topCard := s1.topCard, activeColour := s1.activeColour,
          stock := st', discard := di' }
      refine ⟨s2, hm1.trans (MultiStep.succ hstep' (MultiStep.zero _)),
        by simp only [s2, hact1, hd1, advanceSeat_def], hd1, ht1, hc1, hstdi', fun p ↦ ?_⟩
      by_cases hpm : p.val = m
      · have hp_eq : p = ⟨m, by omega⟩ := Fin.ext hpm
        rw [hp_eq]; simp [s2, hact1, Function.update_self, hh1 ⟨m, by omega⟩, d]
      · have hne : p ≠ ⟨m, by omega⟩ := fun h ↦ hpm (congrArg Fin.val h)
        simp [s2, hact1, Function.update_of_ne hne, hh1 p]
        by_cases hlt : p.val < m <;> simp [hlt, show p.val < m + 1 ↔ p.val < m by omega]

private theorem all_play_pass {N : ℕ} [NeZero N] (ow : Bool) :
    ∀ (m : ℕ), m ≤ N → ∀ (s : GameState N) (playList : List Card) (chCols : List Colour),
      m ≤ playList.length → chCols.length = playList.length →
      s.active = ⟨0, NeZero.pos N⟩ → s.direction = .clockwise →
      s.stock = [] → s.discard = [] →
      validSafeSeq s.topCard s.activeColour playList chCols = true →
      (∀ p : Fin N, p.val < m → playList.getD p.val defaultCard ∈ s.hands p) →
      (∀ p : Fin N, 1 ≤ (s.hands p).card) →
      (∀ p : Fin N, p.val < m → 2 ≤ (s.hands p).card) →
      ∃ s' : GameState N,
        MultiStep true ow m s s' ∧
        s'.active = ⟨m % N, Nat.mod_lt _ (NeZero.pos N)⟩ ∧ s'.direction = .clockwise ∧
        s'.activeColour = (if m = 0 then s.activeColour else chCols.getD (m - 1) .red) ∧
        s'.topCard = (if m = 0 then s.topCard else playList.getD (m - 1) defaultCard) ∧
        s'.stock = [] ∧
        s'.discard =
          (s.topCard :: playList.take (m - 1)).reverse.drop (if m = 0 then 1 else 0) ∧
        (∀ p : Fin N, s'.hands p =
          if p.val < m then (s.hands p).erase (playList.getD p.val defaultCard)
          else s.hands p) := by
  intro m; induction m with
  | zero =>
      intro _ s playList chCols _ _ hact hdir hst hdi _ _ _ _
      exact ⟨s, MultiStep.zero s, by ext; simp [hact], hdir, rfl, rfl, hst, by simp [hdi],
        fun _ ↦ by simp⟩
  | succ m ih =>
      intro hm s playList chCols hlen hch_len hact hdir hst hdi hvalid
        hmem_p hmin1 hmin2
      have hm_lt_N : m < N := by omega
      have hm_lt_len : m < playList.length := by omega
      obtain ⟨s1, hm1, ha1, hd1, hc1, ht1, hst1, hdi1, hh1⟩ :=
        ih (by omega) s playList chCols (by omega) hch_len hact hdir hst hdi hvalid
          (fun p hp ↦ hmem_p p (by omega)) hmin1 (fun p hp ↦ hmin2 p (by omega))
      have hact1 : s1.active = ⟨m, hm_lt_N⟩ := by
        rw [ha1]; ext; simp [Nat.mod_eq_of_lt hm_lt_N]
      have hmin1_s1 : ∀ p : Fin N, 1 ≤ (s1.hands p).card := fun p ↦ by
        rw [hh1 p]; split_ifs with hlt
        · have h2 := hmin2 p (by omega)
          have he := Multiset.card_erase_add_one (hmem_p p (by omega))
          omega
        · exact hmin1 p
      let c := playList.getD m defaultCard; let ch := chCols.getD m .red
      obtain ⟨hsafe_c, hmatch_c, hcol_c⟩ :=
        validSafeSeq_getD s.topCard s.activeColour playList chCols m hm_lt_len hch_len hvalid
      have hleg : Card.legalToPlay (s1.hands s1.active) c s1.topCard s1.activeColour ow := by
        rw [Card.legalToPlay_def]
        refine ⟨?_, ?_, fun _ hwd4 ↦ ?_⟩
        · rw [hact1, hh1 ⟨m, hm_lt_N⟩]; simp only [lt_irrefl, ↓reduceIte]
          exact hmem_p ⟨m, hm_lt_N⟩ (Nat.lt_succ_self m)
        · dsimp only [c]; rw [ht1, hc1]; cases m <;> simpa using hmatch_c
        · have : isSafeCard .wildDrawFour = true := by rw [← hwd4]; exact hsafe_c
          simp [isSafeCard] at this
      have hstep := TurnStep.play (allowVoluntaryDraw := true) (officialWD4 := ow)
        s1 c ch (not_isTerminal_of_pos hmin1_s1) hleg hcol_c
      let s2 := playCardTransition s1 c ch
      have hsafe_c' : isSafeCard c = true := hsafe_c
      have hs2_props : s2.active = ⟨(m + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ ∧
          s2.direction = .clockwise ∧ s2.topCard = c ∧ s2.activeColour = ch ∧
          s2.hands = Function.update s1.hands s1.active ((s1.hands s1.active).erase c) ∧
          s2.stock = [] ∧ s2.discard = s1.topCard :: s1.discard := by
        cases hc : c with
        | wild =>
            simp [s2, playCardTransition_def, hc, hact1, hd1, advanceSeat_def, hst1]
        | wildDrawFour => rw [hc] at hsafe_c'; simp [isSafeCard] at hsafe_c'
        | coloured cc kk =>
            cases kk with
            | number _ =>
                simp [s2, playCardTransition_def, hc, hact1, hd1, advanceSeat_def, hst1]
            | _ => rw [hc] at hsafe_c'; simp [isSafeCard] at hsafe_c'
      rcases hs2_props with ⟨hs2_act, hs2_dir, hs2_top, hs2_col, hs2_hands, hs2_st, hs2_di⟩
      have hdi2 : s2.discard = (s.topCard :: playList.take m).reverse := by
        cases m with
        | zero => simp [hs2_di, hdi1, ht1]
        | succ m' =>
            have hm'_lt : m' < playList.length := by omega
            rw [hs2_di, hdi1, ht1, take_add_one_getD playList m' defaultCard hm'_lt]
            simp [List.reverse_append]
      refine ⟨s2, hm1.trans (MultiStep.succ hstep (MultiStep.zero _)), hs2_act, hs2_dir,
        by simp [hs2_col, ch], by simp [hs2_top, c], hs2_st, by simpa using hdi2, fun p ↦ ?_⟩
      by_cases hpm : p.val = m
      · have hp_eq : p = ⟨m, hm_lt_N⟩ := Fin.ext hpm
        rw [hp_eq]; simp [hs2_hands, hact1, Function.update_self, hh1 ⟨m, hm_lt_N⟩, c]
      · have hne : p ≠ ⟨m, hm_lt_N⟩ := fun h ↦ hpm (congrArg Fin.val h)
        simp [hs2_hands, hact1, Function.update_of_ne hne, hh1 p]
        by_cases hlt : p.val < m <;> simp [hlt, show p.val < m + 1 ↔ p.val < m by omega]

private def IsCycleState (N M : ℕ) [NeZero N] (s : GameState N) (L : List Card)
    (initCol : Colour) : Prop :=
  L.length = N + 1 ∧
  s.active = ⟨0, NeZero.pos N⟩ ∧ s.direction = .clockwise ∧
  (∀ p : Fin N, (s.hands p).card = M) ∧
  s.topCard = L.getD 0 defaultCard ∧ s.activeColour = initCol ∧
  s.stock ++ s.discard = L.drop 1 ∧
  validSafeSeq s.topCard s.activeColour (L.drop 1) (chosenForList initCol (L.drop 1)) = true

private theorem cycleState_step {N M : ℕ} [NeZero N] (hN : 2 ≤ N) (hM : 1 ≤ M) (ow : Bool)
    {s : GameState N} {L : List Card} {initCol : Colour}
    (hs : IsCycleState N M s L initCol)
    (hnext : validSafeSeq (L.reverse.getD 0 defaultCard)
      ((chosenForList initCol (L.drop 1)).getD (N - 1) .red)
      (L.reverse.drop 1)
      (chosenForList ((chosenForList initCol (L.drop 1)).getD (N - 1) .red)
        (L.reverse.drop 1)) = true) :
    ∃ s' : GameState N, MultiStep true ow (2 * N) s s' ∧
      IsCycleState N M s' L.reverse ((chosenForList initCol (L.drop 1)).getD (N - 1) .red) := by
  rcases hs with ⟨hL_len, hact, hdir, hcards, htop, hcol, hpile, hvalid⟩
  have hmin1 : ∀ p : Fin N, 1 ≤ (s.hands p).card := fun p ↦ by rw [hcards p]; omega
  obtain ⟨s1, hm1, ha1, hd1, ht1, hc1, hpile1, hh1⟩ :=
    all_draw_pass ow N (le_refl N) s (L.drop 1) (by simp [hL_len]) hact hdir hpile hmin1
  have ha1' : s1.active = ⟨0, NeZero.pos N⟩ := by rw [ha1]; ext; exact Nat.mod_self N
  have hdropN : (L.drop 1).drop N = [] := by rw [List.drop_eq_nil_iff, List.length_drop]; omega
  rw [hdropN] at hpile1
  have hst1 : s1.stock = [] := by cases h : s1.stock <;> simp [h] at hpile1 ⊢
  have hdi1 : s1.discard = [] := by cases h : s1.discard <;> simp [h] at hpile1 ⊢
  have hmin2_s1 : ∀ p : Fin N, p.val < N → 2 ≤ (s1.hands p).card := fun p hp ↦ by
    rw [hh1 p]; simp [hp, hcards]; omega
  have hmin1_s1 : ∀ p : Fin N, 1 ≤ (s1.hands p).card := fun p ↦ by
    have := hmin2_s1 p p.isLt; omega
  have hmem_s1 : ∀ p : Fin N, p.val < N → (L.drop 1).getD p.val defaultCard ∈ s1.hands p :=
    fun p hp ↦ by rw [hh1 p]; simp [hp]
  obtain ⟨s2, hm2, ha2, hd2, hc2, ht2, hst2, hdi2, hh2⟩ :=
    all_play_pass ow N (le_refl N) s1 (L.drop 1) (chosenForList initCol (L.drop 1))
      (by simp [hL_len]) (chosenForList_length _ _) ha1' hd1
      hst1 hdi1 (by rw [ht1, hc1]; exact hvalid) hmem_s1 hmin1_s1 hmin2_s1
  rw [show 2 * N = N + N by ring]
  have hN_ne : N ≠ 0 := by omega
  rcases L with _ | ⟨c0, rest⟩
  · simp at hL_len
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hL_len
  simp only [List.drop_succ_cons, List.drop_zero, List.getD_cons_zero] at htop ht2 hc2 hdi2 hnext
  have hNm1_lt : N - 1 < rest.length := by omega
  have htakeN : rest.take (N - 1) ++ [rest.getD (N - 1) defaultCard] = rest := by
    rw [← take_add_one_getD rest (N - 1) defaultCard hNm1_lt, show N - 1 + 1 = N by omega]
    exact List.take_of_length_le (by omega)
  have hrev_cons : rest.reverse ++ [c0] =
      rest.getD (N - 1) defaultCard :: ((rest.take (N - 1)).reverse ++ [c0]) := by
    conv_lhs => rw [← htakeN]
    simp [List.reverse_append]
  have htop2 : s2.topCard = (c0 :: rest).reverse.getD 0 defaultCard := by
    rw [ht2]; simp only [hN_ne, ↓reduceIte, List.reverse_cons]
    rw [hrev_cons, List.getD_cons_zero]
  have hpile2 : s2.stock ++ s2.discard = (c0 :: rest).reverse.drop 1 := by
    rw [hst2, hdi2]; simp only [List.nil_append, hN_ne, ↓reduceIte, List.reverse_cons]
    rw [hrev_cons, List.drop_succ_cons, List.drop_zero, ← List.reverse_cons, ht1, htop]; simp
  have hcol2 : s2.activeColour = (chosenForList initCol rest).getD (N - 1) .red := by
    rw [hc2]; simp only [hN_ne, ↓reduceIte]
  refine ⟨s2, hm1.trans hm2, by simp [hL_len], by rw [ha2]; ext; exact Nat.mod_self N, hd2,
    fun p ↦ ?_, htop2, hcol2, hpile2, by rw [htop2, hcol2]; exact hnext⟩
  rw [hh2 p]; simp only [p.isLt, ↓reduceIte]
  rw [Multiset.card_erase_of_mem (hmem_s1 p p.isLt), hh1 p]; simp [p.isLt, hcards]

private theorem iterate_cycleState {N M : ℕ} [NeZero N] (hN : 2 ≤ N) (hM : 1 ≤ M) (ow : Bool)
    {L : List Card} {col0 : Colour}
    (hnext1 : validSafeSeq (L.reverse.getD 0 defaultCard)
      ((chosenForList col0 (L.drop 1)).getD (N - 1) .red)
      (L.reverse.drop 1)
      (chosenForList ((chosenForList col0 (L.drop 1)).getD (N - 1) .red)
        (L.reverse.drop 1)) = true)
    (hnext2 : validSafeSeq (L.getD 0 defaultCard)
      ((chosenForList ((chosenForList col0 (L.drop 1)).getD (N - 1) .red)
        (L.reverse.drop 1)).getD (N - 1) .red)
      (L.drop 1) (chosenForList col0 (L.drop 1)) = true)
    (hcolR : (chosenForList ((chosenForList col0 (L.drop 1)).getD (N - 1) .red)
      (L.reverse.drop 1)).getD (N - 1) .red = col0)
    {s : GameState N} (hs : IsCycleState N M s L col0) :
    ∀ t : ℕ, ∃ s' : GameState N, MultiStep true ow (4 * N * t) s s' ∧ IsCycleState N M s' L col0
  | 0 => ⟨s, MultiStep.zero s, hs⟩
  | t + 1 => by
      obtain ⟨s1, hm1, hs1⟩ := iterate_cycleState hN hM ow hnext1 hnext2 hcolR hs t
      obtain ⟨s2, hm2, hs2⟩ := cycleState_step hN hM ow hs1 hnext1
      have h2 : validSafeSeq (L.getD 0 defaultCard) col0 (L.drop 1)
          (chosenForList col0 (L.drop 1)) = true := by
        convert hnext2 using 2; exact hcolR.symm
      have hnext2' : validSafeSeq (L.reverse.reverse.getD 0 defaultCard)
          ((chosenForList ((chosenForList col0 (L.drop 1)).getD (N - 1) .red)
            (L.reverse.drop 1)).getD (N - 1) .red)
          (L.reverse.reverse.drop 1)
          (chosenForList ((chosenForList ((chosenForList col0 (L.drop 1)).getD (N - 1) .red)
            (L.reverse.drop 1)).getD (N - 1) .red)
            (L.reverse.reverse.drop 1)) = true := by
        rw [hcolR]; simpa [List.reverse_reverse] using h2
      obtain ⟨s3, hm3, hs3⟩ := cycleState_step hN hM ow hs2 hnext2'
      rw [List.reverse_reverse, hcolR] at hs3
      rw [show 4 * N * (t + 1) = 4 * N * t + (2 * N + 2 * N) by ring]
      exact ⟨s3, hm1.trans (hm2.trans hm3), hs3⟩

private def IsHandCycleState (N M : ℕ) [NeZero N] (s : GameState N) (L : List Card)
    (initCol : Colour) : Prop :=
  L.length = N + 1 ∧
  s.active = ⟨0, NeZero.pos N⟩ ∧ s.direction = .clockwise ∧
  (∀ p : Fin N, (s.hands p).card = M) ∧
  (∀ p : Fin N, (L.drop 1).getD p.val defaultCard ∈ s.hands p) ∧
  s.topCard = L.getD 0 defaultCard ∧ s.activeColour = initCol ∧
  s.stock = [] ∧ s.discard = [] ∧
  validSafeSeq s.topCard s.activeColour (L.drop 1) (chosenForList initCol (L.drop 1)) = true

private theorem handCycleState_step {N M : ℕ} [NeZero N] (hN : 2 ≤ N) (hM : 2 ≤ M) (ow : Bool)
    {s : GameState N} {L : List Card} {initCol : Colour}
    (hs : IsHandCycleState N M s L initCol)
    (hnext : validSafeSeq (L.reverse.getD 0 defaultCard)
      ((chosenForList initCol (L.drop 1)).getD (N - 1) .red)
      (L.reverse.drop 1)
      (chosenForList ((chosenForList initCol (L.drop 1)).getD (N - 1) .red)
        (L.reverse.drop 1)) = true) :
    ∃ s' : GameState N, MultiStep true ow (2 * N) s s' ∧
      IsHandCycleState N M s' L.reverse ((chosenForList initCol (L.drop 1)).getD (N - 1) .red) := by
  rcases hs with ⟨hL_len, hact, hdir, hcards, hmem, htop, hcol, hst, hdi, hvalid⟩
  have hmin1 : ∀ p : Fin N, 1 ≤ (s.hands p).card := fun p ↦ by rw [hcards p]; omega
  have hmin2 : ∀ p : Fin N, p.val < N → 2 ≤ (s.hands p).card := fun p _ ↦ by rw [hcards p]; omega
  obtain ⟨s1, hm1, ha1, hd1, hc1, ht1, hst1, hdi1, hh1⟩ :=
    all_play_pass ow N (le_refl N) s (L.drop 1) (chosenForList initCol (L.drop 1))
      (by simp [hL_len]) (chosenForList_length _ _) hact hdir hst hdi hvalid
      (fun p _ ↦ hmem p) hmin1 hmin2
  have ha1' : s1.active = ⟨0, NeZero.pos N⟩ := by rw [ha1]; ext; exact Nat.mod_self N
  have hcards_s1 : ∀ p : Fin N, (s1.hands p).card = M - 1 := fun p ↦ by
    have hpN : p.val < N := p.isLt
    rw [hh1 p]; simp only [hpN, ↓reduceIte]
    have he := Multiset.card_erase_add_one (hmem p)
    rw [hcards p] at he; omega
  have hmin1_s1 : ∀ p : Fin N, 1 ≤ (s1.hands p).card := fun p ↦ by
    rw [hcards_s1 p]; omega
  have hN_ne : N ≠ 0 := by omega
  rcases L with _ | ⟨c0, rest⟩
  · simp at hL_len
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hL_len
  simp only [List.drop_succ_cons, List.drop_zero, List.getD_cons_zero] at htop ht1 hc1 hdi1 hnext
  have hNm1_lt : N - 1 < rest.length := by omega
  have htakeN : rest.take (N - 1) ++ [rest.getD (N - 1) defaultCard] = rest := by
    rw [← take_add_one_getD rest (N - 1) defaultCard hNm1_lt, show N - 1 + 1 = N by omega]
    exact List.take_of_length_le (by omega)
  have hrev_cons : rest.reverse ++ [c0] =
      rest.getD (N - 1) defaultCard :: ((rest.take (N - 1)).reverse ++ [c0]) := by
    conv_lhs => rw [← htakeN]
    simp [List.reverse_append]
  have htop1 : s1.topCard = (c0 :: rest).reverse.getD 0 defaultCard := by
    rw [ht1]; simp only [hN_ne, ↓reduceIte, List.reverse_cons]
    rw [hrev_cons, List.getD_cons_zero]
  have hpile1 : s1.stock ++ s1.discard = (c0 :: rest).reverse.drop 1 := by
    rw [hst1, hdi1]; simp only [List.nil_append, hN_ne, ↓reduceIte, List.reverse_cons]
    rw [hrev_cons, List.drop_succ_cons, List.drop_zero, ← List.reverse_cons, htop]; simp
  have hcol1 : s1.activeColour = (chosenForList initCol rest).getD (N - 1) .red := by
    rw [hc1]; simp only [hN_ne, ↓reduceIte]
  obtain ⟨s2, hm2, ha2, hd2, ht2, hc2, hpile2, hh2⟩ :=
    all_draw_pass ow N (le_refl N) s1 ((c0 :: rest).reverse.drop 1)
      (by simp [hL_len]) ha1' hd1 hpile1 hmin1_s1
  have ha2' : s2.active = ⟨0, NeZero.pos N⟩ := by rw [ha2]; ext; exact Nat.mod_self N
  have hdropN : ((c0 :: rest).reverse.drop 1).drop N = [] := by
    rw [List.drop_eq_nil_iff, List.length_drop, List.length_reverse, List.length_cons]; omega
  rw [hdropN] at hpile2
  have hst2 : s2.stock = [] := by cases h : s2.stock <;> simp [h] at hpile2 ⊢
  have hdi2 : s2.discard = [] := by cases h : s2.discard <;> simp [h] at hpile2 ⊢
  rw [show 2 * N = N + N by ring]
  refine ⟨s2, hm1.trans hm2, by simp [hL_len], ha2', hd2,
    fun p ↦ ?_, fun p ↦ ?_, by rw [ht2]; exact htop1, by rw [hc2]; exact hcol1, hst2, hdi2,
    by rw [ht2, hc2, htop1, hcol1]; exact hnext⟩
  · have hpN : p.val < N := p.isLt
    rw [hh2 p]; simp only [hpN, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, hcards_s1 p]
    omega
  · have hpN : p.val < N := p.isLt
    rw [hh2 p]; simp [hpN]

private theorem iterate_handCycleState {N M : ℕ} [NeZero N] (hN : 2 ≤ N) (hM : 2 ≤ M) (ow : Bool)
    {L : List Card} {col0 : Colour}
    (hnext1 : validSafeSeq (L.reverse.getD 0 defaultCard)
      ((chosenForList col0 (L.drop 1)).getD (N - 1) .red)
      (L.reverse.drop 1)
      (chosenForList ((chosenForList col0 (L.drop 1)).getD (N - 1) .red)
        (L.reverse.drop 1)) = true)
    (hnext2 : validSafeSeq (L.getD 0 defaultCard)
      ((chosenForList ((chosenForList col0 (L.drop 1)).getD (N - 1) .red)
        (L.reverse.drop 1)).getD (N - 1) .red)
      (L.drop 1) (chosenForList col0 (L.drop 1)) = true)
    (hcolR : (chosenForList ((chosenForList col0 (L.drop 1)).getD (N - 1) .red)
      (L.reverse.drop 1)).getD (N - 1) .red = col0)
    {s : GameState N} (hs : IsHandCycleState N M s L col0) :
    ∀ t : ℕ, ∃ s' : GameState N, MultiStep true ow (4 * N * t) s s' ∧
      IsHandCycleState N M s' L col0
  | 0 => ⟨s, MultiStep.zero s, hs⟩
  | t + 1 => by
      obtain ⟨s1, hm1, hs1⟩ := iterate_handCycleState hN hM ow hnext1 hnext2 hcolR hs t
      obtain ⟨s2, hm2, hs2⟩ := handCycleState_step hN hM ow hs1 hnext1
      have h2 : validSafeSeq (L.getD 0 defaultCard) col0 (L.drop 1)
          (chosenForList col0 (L.drop 1)) = true := by
        convert hnext2 using 2; exact hcolR.symm
      have hnext2' : validSafeSeq (L.reverse.reverse.getD 0 defaultCard)
          ((chosenForList ((chosenForList col0 (L.drop 1)).getD (N - 1) .red)
            (L.reverse.drop 1)).getD (N - 1) .red)
          (L.reverse.reverse.drop 1)
          (chosenForList ((chosenForList ((chosenForList col0 (L.drop 1)).getD (N - 1) .red)
            (L.reverse.drop 1)).getD (N - 1) .red)
            (L.reverse.reverse.drop 1)) = true := by
        rw [hcolR]; simpa [List.reverse_reverse] using h2
      obtain ⟨s3, hm3, hs3⟩ := handCycleState_step hN hM ow hs2 hnext2'
      rw [List.reverse_reverse, hcolR] at hs3
      rw [show 4 * N * (t + 1) = 4 * N * t + (2 * N + 2 * N) by ring]
      exact ⟨s3, hm1.trans (hm2.trans hm3), hs3⟩

/-- Section 4 (`\label{sec:long}`, line 94): under the official voluntary-draw rules
(`allowVoluntaryDraw = true`), for any `N ≥ 2`, `M ≥ 1`, and `N * M + 1 ≤ 108` satisfying
`2 ≤ M ∨ 2 * N + 1 ≤ 108`, a round can continue past any finite turn horizon `K` without
terminating. -/
theorem official_round_length_unbounded {N M : ℕ} [NeZero N]
    (hN : 2 ≤ N) (hM : 1 ≤ M) (hNM : N * M + 1 ≤ 108)
    (hroom : 2 ≤ M ∨ 2 * N + 1 ≤ 108)
    (officialWD4 : Bool) (K : ℕ) :
    ∃ s₀ : GameState N, IsStandardDeal M s₀ ∧
      ∃ sK : GameState N, MultiStep true officialWD4 K s₀ sK ∧ ¬ sK.isTerminal := by
  have h2N : 2 * N + 1 ≤ 108 := by
    cases hroom with
    | inl hM2 =>
        have : N * 2 ≤ N * M := Nat.mul_le_mul_left N hM2
        omega
    | inr h2N => exact h2N
  have hN_le : N ≤ 53 := by omega
  have h54 : safePool54.length = 54 := by decide
  let L := safePool54.take (N + 1)
  have hL_len : L.length = N + 1 := by simp [L, List.length_take, h54]; omega
  have hL_sub : (↑L : Multiset Card) ≤ standardDeck :=
    (sublist_coe_le (List.take_sublist _ _)).trans safePool54_le_standardDeck
  obtain ⟨hpool_len, hLpool_le⟩ := used_diff_pool_props L hL_len hL_sub
  let pool := standardDeckList.diff L
  have hL0 : L.getD 0 defaultCard = .wild := by
    dsimp [L, safePool54]; simp [List.getD]
  have hL_split : (↑L : Multiset Card) = {L.getD 0 defaultCard} + ↑(L.drop 1) := by
    have h1 : L = [L.getD 0 defaultCard] ++ L.drop 1 := by
      have := take_add_one_getD L 0 defaultCard (by omega)
      rw [List.take_zero, List.nil_append] at this
      conv_lhs => rw [← List.take_append_drop 1 L, this]
    rw [h1, ← Multiset.coe_add]; rfl
  obtain ⟨hv1, hv2, hv3, hcolR⟩ := safePool54_valid ⟨N, by omega⟩ hN
  dsimp only at hv1 hv2 hv3 hcolR
  have hcol_init : ∀ c k, L.getD 0 defaultCard = .coloured c k → Colour.red = c := by
    intro c k h; rw [hL0] at h; cases h
  by_cases hM1 : M = 1
  · subst hM1
    let filler := pool.take N
    have hfiller_bound : N ≤ pool.length := by rw [hpool_len]; omega
    have hfiller_len : filler.length = N := by simp [filler, List.length_take, hfiller_bound]
    let s₀ : GameState N :=
      { hands := fun p ↦ ↑((filler.drop p.val).take 1)
        active := ⟨0, NeZero.pos N⟩, direction := .clockwise
        topCard := L.getD 0 defaultCard, activeColour := .red
        stock := L.drop 1, discard := [] }
    have hcards_s₀ : ∀ p : Fin N, (s₀.hands p).card = 1 := fun p ↦ by
      have hle_mul : p.val + 1 ≤ N := p.isLt
      dsimp only [s₀]; rw [Multiset.coe_card, List.length_take, List.length_drop, hfiller_len]
      exact Nat.min_eq_left (by omega)
    have hdeal : IsStandardDeal 1 s₀ := by
      rw [IsStandardDeal_def]
      dsimp only [s₀]
      refine ⟨hcards_s₀, rfl, rfl, rfl, hcol_init, ?_⟩
      have hsum_le : (∑ p : Fin N, (↑((filler.drop p.val).take 1) : Multiset Card)) ≤ ↑pool := by
        have h1 : (∑ p : Fin N, (↑((filler.drop (p.val * 1)).take 1) : Multiset Card)) ≤ ↑pool :=
          (sum_take_drop_le_multiset filler N 1 (by omega)).trans
            (sublist_coe_le ((List.take_sublist _ _).trans (List.take_sublist _ _)))
        simp only [Nat.mul_one] at h1
        exact h1
      calc (∑ p : Fin N, (↑((filler.drop p.val).take 1) : Multiset Card)) +
            {L.getD 0 defaultCard} + ↑(L.drop 1)
          = (∑ p : Fin N, (↑((filler.drop p.val).take 1) : Multiset Card)) + ↑L := by
              rw [add_assoc, ← hL_split]
        _ ≤ ↑pool + ↑L := add_le_add_left hsum_le _
        _ = ↑L + ↑pool := by ac_rfl
        _ ≤ standardDeck := hLpool_le
    have hs0_cycle : IsCycleState N 1 s₀ L .red :=
      ⟨hL_len, rfl, rfl, hcards_s₀, rfl, rfl, by simp [s₀], hv1⟩
    obtain ⟨sEnd, hmEnd, hsEnd⟩ :=
      iterate_cycleState hN (le_refl 1) officialWD4 hv2 hv3 hcolR hs0_cycle K
    refine ⟨s₀, hdeal, hmEnd.exists_prefix (by nlinarith : K ≤ 4 * N * K)
      (not_isTerminal_of_pos fun p ↦ ?_)⟩
    rw [hsEnd.2.2.2.1 p]
  · have hM2 : 2 ≤ M := by omega
    let filler := pool.take (N * (M - 1))
    have hfiller_bound : N * (M - 1) ≤ pool.length := by
      have hle : N ≤ N * M := Nat.le_mul_of_pos_right N (by omega)
      have hmul : N * (M - 1) + N = N * M := by
        rw [Nat.mul_sub, Nat.mul_one]; omega
      have hNM' : N * (M - 1) + N + 1 ≤ 108 := by rwa [hmul]
      rw [hpool_len]
      generalize N * (M - 1) = k at hNM' ⊢
      omega
    have hfiller_len : filler.length = N * (M - 1) := by
      simp [filler, List.length_take, hfiller_bound]
    let s₀ : GameState N :=
      { hands := fun p ↦
          {(L.drop 1).getD p.val defaultCard} + ↑((filler.drop (p.val * (M - 1))).take (M - 1))
        active := ⟨0, NeZero.pos N⟩, direction := .clockwise
        topCard := L.getD 0 defaultCard, activeColour := .red
        stock := [], discard := [] }
    have hcards_s₀ : ∀ p : Fin N, (s₀.hands p).card = M := fun p ↦ by
      have hle_mul : p.val * (M - 1) + (M - 1) ≤ N * (M - 1) := by
        rw [show p.val * (M - 1) + (M - 1) = (p.val + 1) * (M - 1) by ring]
        exact Nat.mul_le_mul_right (M - 1) p.isLt
      dsimp only [s₀]
      rw [Multiset.card_add, Multiset.card_singleton, Multiset.coe_card, List.length_take,
        List.length_drop, hfiller_len, Nat.min_eq_left (by omega)]
      omega
    have hmem_s₀ : ∀ p : Fin N, (L.drop 1).getD p.val defaultCard ∈ s₀.hands p := fun p ↦ by
      simp [s₀]
    have hdeal : IsStandardDeal M s₀ := by
      rw [IsStandardDeal_def]
      dsimp only [s₀]
      refine ⟨hcards_s₀, rfl, rfl, rfl, hcol_init, ?_⟩
      simp only [Multiset.coe_nil, add_zero]
      have hsum_safe : (∑ p : Fin N, ({(L.drop 1).getD p.val defaultCard} : Multiset Card)) =
          ↑(L.drop 1) := by
        have hlen_drop : (L.drop 1).length = N := by simp [hL_len]
        have hpart : ∀ n : ℕ, n ≤ N →
            (∑ p ∈ Finset.univ.filter (fun p : Fin N ↦ p.val < n),
              ({(L.drop 1).getD p.val defaultCard} : Multiset Card)) = ↑((L.drop 1).take n) := by
          intro n; induction n with
          | zero => intro _; simp
          | succ n ih =>
              intro hn
              have hfilt : Finset.univ.filter (fun p : Fin N ↦ p.val < n + 1) =
                  insert ⟨n, hn⟩ (Finset.univ.filter (fun p : Fin N ↦ p.val < n)) := by
                ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff]
                omega
              rw [hfilt, Finset.sum_insert (by simp), ih (by omega),
                take_add_one_getD (L.drop 1) n defaultCard (by omega), add_comm]
              simp [← Multiset.coe_add]
        have hfull := hpart N (le_refl N)
        have huniv : Finset.univ.filter (fun p : Fin N ↦ p.val < N) = Finset.univ := by
          ext p; simp
        rw [huniv, List.take_of_length_le (by omega)] at hfull
        exact hfull
      have hsum_fill :
          (∑ p : Fin N, (↑((filler.drop (p.val * (M - 1))).take (M - 1)) : Multiset Card)) ≤
          ↑pool :=
        (sum_take_drop_le_multiset filler N (M - 1) (by omega)).trans
          (sublist_coe_le ((List.take_sublist _ _).trans (List.take_sublist _ _)))
      calc (∑ p : Fin N, ({(L.drop 1).getD p.val defaultCard} +
              ↑((filler.drop (p.val * (M - 1))).take (M - 1)))) + {L.getD 0 defaultCard}
          = ((∑ p : Fin N, ({(L.drop 1).getD p.val defaultCard} : Multiset Card)) +
              {L.getD 0 defaultCard}) +
              ∑ p : Fin N, (↑((filler.drop (p.val * (M - 1))).take (M - 1)) : Multiset Card) := by
              rw [Finset.sum_add_distrib]; ac_rfl
        _ = ↑L +
              ∑ p : Fin N, (↑((filler.drop (p.val * (M - 1))).take (M - 1)) : Multiset Card) := by
              rw [hsum_safe, add_comm _ {L.getD 0 defaultCard}, ← hL_split]
        _ ≤ ↑L + ↑pool := add_le_add_right hsum_fill _
        _ ≤ standardDeck := hLpool_le
    have hs0_cycle : IsHandCycleState N M s₀ L .red :=
      ⟨hL_len, rfl, rfl, hcards_s₀, hmem_s₀, rfl, rfl, rfl, rfl, hv1⟩
    obtain ⟨sEnd, hmEnd, hsEnd⟩ :=
      iterate_handCycleState hN hM2 officialWD4 hv2 hv3 hcolR hs0_cycle K
    refine ⟨s₀, hdeal, hmEnd.exists_prefix (by nlinarith : K ≤ 4 * N * K)
      (not_isTerminal_of_pos fun p ↦ ?_)⟩
    rw [hsEnd.2.2.2.1 p]; omega

end

end Papers.arxiv_2610_14076
