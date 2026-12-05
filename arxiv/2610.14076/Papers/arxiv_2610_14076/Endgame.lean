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

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2610_14076.Rules
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Wild Draw Four Hoard Endgame and Strategy Space

Formalizes Sections 5.3 and 6 (`\label{eq:limit}`, and `\label{sec:games}`)
of Pragyaan Gaur, *How long is a game of Uno? A counting law for large hands and the Wild Draw
Four hoard* (`arXiv:2610.14076v1`).

## Main declarations

- `round_length_limit_formula`: asymptotic round-length limit `T / (N * M) → 26 / 23 + E / (23 * N)`
  combining the main phase (`26 / 23`) and endgame (`E * (M / 23)`).
- `pureHoardState`, `EvenEndgameInvariant`, `even_players_endgame_exact_turns`: exact step-by-step
  invariant and exact round duration `(h - 1) * k + 1` in the `N = 2 * k` pure-hoard endgame under
  the official Wild Draw Four rule.
- `even_players_endgame_rate`, `even_players_total_limit`: the even-`N` endgame rate `E = N / 2`
  and universal asymptotic limit `T / (N * M) → 53 / 46`.
- `even_players_loser_average_cards`: average loser hand size `(5 * N) / (46 * (N - 1)) * M` for
  even `N`, specializing to `(5 / 23) * M` when `N = 2`.
- `StrategyProfile`, `strategyProfile_card`: the 48-strategy configuration space from Section 6.

## Source correspondence

- `uno.tex`, Section 5.3 (`\eqref{eq:limit}`, line 159; Proposition 5 `\label{prop:even}`,
  lines 162–168; loser hand average, line 170) and Section 6 (`\label{sec:games}`, line 223).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_14076

public section

/-! ### Section 5.3: Asymptotic round-length limit (`\eqref{eq:limit}`) -/

/-- Asymptotic round-length limit combining a main phase of normalized length `26 / 23` and an
endgame of length `E * (M / 23)` (`uno.tex`, Equation `\eqref{eq:limit}`, line 159). -/
theorem round_length_limit_formula {N : ℕ} (hN : 1 ≤ N) (E : ℝ)
    {T_main T_end : ℕ → ℝ}
    (hmain : Filter.Tendsto (fun M : ℕ ↦ T_main M / ((N : ℝ) * M))
      Filter.atTop (nhds (26 / 23)))
    (hend : Filter.Tendsto (fun M : ℕ ↦ T_end M / ((M : ℝ) / 23))
      Filter.atTop (nhds E)) :
    Filter.Tendsto (fun M : ℕ ↦ (T_main M + T_end M) / ((N : ℝ) * M))
      Filter.atTop (nhds (26 / 23 + E / (23 * N))) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hend_scaled : Filter.Tendsto
      (fun M : ℕ ↦ (1 / (23 * (N : ℝ))) * (T_end M / ((M : ℝ) / 23)))
      Filter.atTop (nhds (E / (23 * N))) := by
    have hmul := hend.const_mul (1 / (23 * (N : ℝ)))
    have heq : (1 / (23 * (N : ℝ))) * E = E / (23 * N) := by ring
    rwa [heq] at hmul
  have hsum := hmain.add hend_scaled
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop 0] with M hM
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  field_simp

/-! ### Section 5.3: Pure-hoard endgame model and even-`N` exact dynamics (Proposition 5) -/

/-- Initial endgame state in which each of the `N` players holds `h` Wild Draw Four cards and no
coloured cards, seat `0` is active in clockwise order, `topCard` is a red `0`
(`activeColour = .red`), and the discard pile is empty (`uno.tex`, Proposition 5, line 162). -/
@[expose] def pureHoardState (N h : ℕ) [NeZero N] (stock : List Card) : GameState N where
  hands := fun _ ↦ Multiset.replicate h .wildDrawFour
  active := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  direction := .clockwise
  topCard := .coloured .red (.number 0)
  activeColour := .red
  stock := stock
  discard := []

@[simp] theorem pureHoardState_hands (N h : ℕ) [NeZero N] (stock : List Card) (p : Fin N) :
    (pureHoardState N h stock).hands p = Multiset.replicate h .wildDrawFour :=
  rfl

@[simp] theorem pureHoardState_active (N h : ℕ) [NeZero N] (stock : List Card) :
    (pureHoardState N h stock).active = ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ :=
  rfl

@[simp] theorem pureHoardState_direction (N h : ℕ) [NeZero N] (stock : List Card) :
    (pureHoardState N h stock).direction = .clockwise :=
  rfl

@[simp] theorem pureHoardState_topCard (N h : ℕ) [NeZero N] (stock : List Card) :
    (pureHoardState N h stock).topCard = .coloured .red (.number 0) :=
  rfl

@[simp] theorem pureHoardState_activeColour (N h : ℕ) [NeZero N] (stock : List Card) :
    (pureHoardState N h stock).activeColour = .red :=
  rfl

@[simp] theorem pureHoardState_stock (N h : ℕ) [NeZero N] (stock : List Card) :
    (pureHoardState N h stock).stock = stock :=
  rfl

@[simp] theorem pureHoardState_discard (N h : ℕ) [NeZero N] (stock : List Card) :
    (pureHoardState N h stock).discard = [] :=
  rfl

/-- Number of Wild Draw Fours played by the `j`-th even seat `2 * j` (and number of 4-card
penalties drawn by the `j`-th odd seat `2 * j + 1`) after `t` turns in a `2 * k`-player
pure-hoard endgame. -/
@[expose] def evenEndgameQuota (k t j : ℕ) : ℕ :=
  t / k + if j < t % k then 1 else 0

/-- Evaluation of `evenEndgameQuota`. -/
@[simp] theorem evenEndgameQuota_apply (k t j : ℕ) :
    evenEndgameQuota k t j = t / k + if j < t % k then 1 else 0 :=
  rfl

private theorem evenEndgameQuota_lt_of_lt {k h t j : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    (ht : t < (h - 1) * k) :
    evenEndgameQuota k t j < h := by
  have hdiv : t / k < h - 1 := (Nat.div_lt_iff_lt_mul hk).2 ht
  simp only [evenEndgameQuota]
  split_ifs <;> omega

private theorem evenEndgameQuota_succ {k t j : ℕ} (hk : 1 ≤ k) (hj : j < k) :
    evenEndgameQuota k (t + 1) j =
      evenEndgameQuota k t j + if j = t % k then 1 else 0 := by
  simp only [evenEndgameQuota]
  have hmod_lt : t % k < k := Nat.mod_lt t hk
  have hdecomp : t + 1 = (t % k + 1) + k * (t / k) := by
    have h := Nat.div_add_mod t k
    omega
  by_cases hwrap : t % k + 1 < k
  · have hdiv : (t + 1) / k = t / k := by
      rw [hdecomp, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hwrap, zero_add]
    have hmod : (t + 1) % k = t % k + 1 := by
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwrap]
    rw [hdiv, hmod]
    split_ifs <;> omega
  · have heq : t % k + 1 = k := by omega
    have hdiv : (t + 1) / k = t / k + 1 := by
      rw [hdecomp, heq, Nat.add_mul_div_left _ _ hk, Nat.div_self hk]
      omega
    have hmod : (t + 1) % k = 0 := by
      rw [hdecomp, heq, Nat.add_mul_mod_self_left, Nat.mod_self]
    rw [hdiv, hmod]
    split_ifs <;> omega

/-- Exact state invariant at step `t ≤ (h - 1) * k` of the `N = 2 * k` pure-hoard endgame:
- seat `⟨(2 * t) % N, _⟩` is active (always an even seat),
- play direction remains `.clockwise`,
- `s.stock.length + 4 * t = stock.length`,
- each odd seat `2 * j + 1` holds `h` Wild Draw Fours plus `4 * evenEndgameQuota k t j` drawn
  cards,
- each even seat `2 * j` holds `h - evenEndgameQuota k t j` Wild Draw Fours and no coloured
  cards. -/
def EvenEndgameInvariant (N k h : ℕ) [NeZero N] (stock : List Card) (t : ℕ)
    (s : GameState N) : Prop :=
  s.active = ⟨(2 * t) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩ ∧
  s.direction = .clockwise ∧
  s.stock.length + 4 * t = stock.length ∧
  (∀ (j : ℕ) (hj : 2 * j + 1 < N),
    ∃ drawn : Multiset Card,
      drawn.card = 4 * evenEndgameQuota k t j ∧
      s.hands ⟨2 * j + 1, hj⟩ = Multiset.replicate h .wildDrawFour + drawn) ∧
  (∀ (j : ℕ) (hj : 2 * j < N),
    s.hands ⟨2 * j, hj⟩ = Multiset.replicate (h - evenEndgameQuota k t j) .wildDrawFour)

/-- Under `EvenEndgameInvariant` at step `t ≤ (h - 1) * k` with `1 ≤ h`, every even seat holds
only Wild Draw Fours (no card of any colour). -/
theorem EvenEndgameInvariant.even_seat_only_wildDrawFour {N k h : ℕ} [NeZero N]
    {stock : List Card} {t : ℕ} {s : GameState N}
    (hinv : EvenEndgameInvariant N k h stock t s) {j : ℕ} (hj : 2 * j < N) :
    ∀ c ∈ s.hands ⟨2 * j, hj⟩, c = .wildDrawFour := by
  rcases hinv with ⟨_, _, _, _, heven⟩
  rw [heven j hj]
  intro c hc
  exact (Multiset.mem_replicate.mp hc).2

/-- Under `EvenEndgameInvariant` at step `t ≤ (h - 1) * k` with `1 ≤ h`, playing `.wildDrawFour`
is always legal for the active player under the official rule `officialWD4 = true`. -/
theorem EvenEndgameInvariant.active_wildDrawFour_legal {N k h : ℕ} [NeZero N]
    (hN : N = 2 * k) (hk : 1 ≤ k) (hh : 1 ≤ h)
    {stock : List Card} {t : ℕ} (ht : t ≤ (h - 1) * k) {s : GameState N}
    (hinv : EvenEndgameInvariant N k h stock t s) :
    Card.legalToPlay (s.hands s.active) .wildDrawFour s.topCard s.activeColour true := by
  have hmod_lt : t % k < k := Nat.mod_lt t hk
  have h2t : 2 * t = 2 * (t % k) + (t / k) * N := by
    calc 2 * t = 2 * (k * (t / k) + t % k) := by rw [Nat.div_add_mod]
      _ = 2 * (t % k) + (t / k) * N := by rw [hN]; ring
  have hact_val : (2 * t) % N = 2 * (t % k) := by
    rw [h2t, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hj0 : 2 * (t % k) < N := by omega
  rcases hinv with ⟨hact, _, _, _, heven⟩
  have hact_eq : s.active = ⟨2 * (t % k), hj0⟩ := by
    ext
    simp [hact, hact_val]
  rw [hact_eq, heven (t % k) hj0]
  have hq : evenEndgameQuota k t (t % k) < h := by
    by_cases hlt : t < (h - 1) * k
    · exact evenEndgameQuota_lt_of_lt hk hh hlt
    · have heq : t = (h - 1) * k := by omega
      subst heq
      have hdiv : ((h - 1) * k) / k = h - 1 := Nat.mul_div_cancel _ hk
      have hmod : ((h - 1) * k) % k = 0 := Nat.mul_mod_left _ _
      simp [evenEndgameQuota, hdiv, hmod]
      omega
  refine (Card.legalToPlay_def _ _ _ _ _).mpr
    ⟨Multiset.mem_replicate.mpr ⟨by omega, rfl⟩, rfl, ?_⟩
  intro _ _ c hc hcol
  rcases Multiset.mem_replicate.mp hc with ⟨_, rfl⟩
  cases hcol

/-- Under `EvenEndgameInvariant` at step `t ≤ (h - 1) * k` with `1 ≤ h`, the state is not
terminal (`¬ s.isTerminal`). -/
theorem EvenEndgameInvariant.not_isTerminal {N k h : ℕ} [NeZero N]
    (hN : N = 2 * k) (hk : 1 ≤ k) (hh : 1 ≤ h)
    {stock : List Card} {t : ℕ} (ht : t ≤ (h - 1) * k) {s : GameState N}
    (hinv : EvenEndgameInvariant N k h stock t s) :
    ¬ s.isTerminal := by
  intro hterm
  rcases (GameState.isTerminal_def s).mp hterm with ⟨p, hp⟩
  rcases hinv with ⟨_, _, _, hodd, heven⟩
  by_cases hpar : p.val % 2 = 0
  · set j := p.val / 2
    have hp_eq : p = ⟨2 * j, by omega⟩ := by ext; simp [j]; omega
    rw [hp_eq, heven j (by omega), Multiset.card_replicate] at hp
    have hq : evenEndgameQuota k t j < h := by
      by_cases hlt : t < (h - 1) * k
      · exact evenEndgameQuota_lt_of_lt hk hh hlt
      · have heq : t = (h - 1) * k := by omega
        subst heq
        have hdiv : ((h - 1) * k) / k = h - 1 := Nat.mul_div_cancel _ hk
        have hmod : ((h - 1) * k) % k = 0 := Nat.mul_mod_left _ _
        simp [evenEndgameQuota, hdiv, hmod]
        omega
    omega
  · set j := p.val / 2
    have hp_eq : p = ⟨2 * j + 1, by omega⟩ := by ext; simp [j]; omega
    rcases hodd j (by omega) with ⟨drawn, _, hhand⟩
    rw [hp_eq, hhand, Multiset.card_add, Multiset.card_replicate] at hp
    omega

private theorem evenEndgameInvariant_zero {N k h : ℕ} [NeZero N]
    (stock : List Card) :
    EvenEndgameInvariant N k h stock 0 (pureHoardState N h stock) := by
  refine ⟨?_, rfl, by simp, ?_, ?_⟩
  · ext; simp
  · intro j hj
    refine ⟨0, by simp, by simp⟩
  · intro j hj
    simp

private theorem drawFromDeck_four_of_four_le {stock discard : List Card}
    (hstock : 4 ≤ stock.length) :
    ∃ drawn : List Card, drawn.length = 4 ∧
      drawFromDeck 4 stock discard = (drawn, stock.drop 4, discard) := by
  rcases stock with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, _ | ⟨c₄, rest⟩⟩⟩⟩ <;>
    simp at hstock
  exact ⟨[c₁, c₂, c₃, c₄], rfl, rfl⟩

private theorem advanceSeat_clockwise_val {N : ℕ} [NeZero N] (seat : Fin N) (m : ℕ) :
    (advanceSeat seat .clockwise m).val = (seat.val + m) % N :=
  rfl

private theorem wd4Transition_active {N : ℕ} [NeZero N] (s : GameState N)
    (chosen : Colour) :
    (playCardTransition s .wildDrawFour chosen).active =
      advanceSeat s.active s.direction 2 :=
  rfl

private theorem wd4Transition_direction {N : ℕ} [NeZero N] (s : GameState N)
    (chosen : Colour) :
    (playCardTransition s .wildDrawFour chosen).direction = s.direction :=
  rfl

private theorem wd4Transition_stock {N : ℕ} [NeZero N] (s : GameState N)
    (chosen : Colour) :
    (playCardTransition s .wildDrawFour chosen).stock =
      (drawFromDeck 4 s.stock (s.topCard :: s.discard)).2.1 :=
  rfl

private theorem wd4Transition_hands {N : ℕ} [NeZero N] (s : GameState N)
    (chosen : Colour) :
    (playCardTransition s .wildDrawFour chosen).hands =
      let p := s.active
      let base := Function.update s.hands p ((s.hands p).erase .wildDrawFour)
      let victim := advanceSeat p s.direction 1
      let drawn := drawFromDeck 4 s.stock (s.topCard :: s.discard)
      Function.update base victim (base victim + ↑drawn.1) :=
  rfl

private theorem evenEndgameInvariant_step {N k h : ℕ} [NeZero N]
    (hN : N = 2 * k) (hk : 1 ≤ k) (hh : 1 ≤ h)
    {stock : List Card} (hstock : 4 * ((h - 1) * k + 1) ≤ stock.length)
    {t : ℕ} (ht : t ≤ (h - 1) * k) {s s' : GameState N}
    (hinv : EvenEndgameInvariant N k h stock t s)
    (hstep : TurnStep false true s s') :
    EvenEndgameInvariant N k h stock (t + 1) s' := by
  have hleg_wd4 := hinv.active_wildDrawFour_legal hN hk hh ht
  rcases hinv with ⟨hact, hdir, hlen, hodd, heven⟩
  have hmod_lt : t % k < k := Nat.mod_lt t hk
  have h2t : 2 * t = 2 * (t % k) + (t / k) * N := by
    calc 2 * t = 2 * (k * (t / k) + t % k) := by rw [Nat.div_add_mod]
      _ = 2 * (t % k) + (t / k) * N := by rw [hN]; ring
  have hact_val : (2 * t) % N = 2 * (t % k) := by
    rw [h2t, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hj0 : 2 * (t % k) < N := by omega
  have hact_eq : s.active = ⟨2 * (t % k), hj0⟩ := by
    ext
    simp [hact, hact_val]
  cases hstep with
  | drawPass d stock' discard' _ hno _ =>
      rcases hno with h | h
      · cases h
      · exact absurd hleg_wd4 (h .wildDrawFour)
  | drawPlay d stock' discard' chosen _ hno _ _ _ =>
      rcases hno with h | h
      · cases h
      · exact absurd hleg_wd4 (h .wildDrawFour)
  | play card chosen _ hleg _ =>
      have hcard_wd4 : card = .wildDrawFour := by
        rcases (Card.legalToPlay_def _ _ _ _ _).mp hleg with ⟨hmem, _, _⟩
        rw [hact_eq, heven (t % k) hj0] at hmem
        exact (Multiset.mem_replicate.mp hmem).2
      subst hcard_wd4
      have hstock4 : 4 ≤ s.stock.length := by omega
      rcases drawFromDeck_four_of_four_le hstock4 with ⟨drawn, hdrawn_len, hdraw⟩
      have hvictim : advanceSeat s.active s.direction 1 = ⟨2 * (t % k) + 1, by omega⟩ := by
        ext
        rw [hdir, advanceSeat_clockwise_val, hact_eq]
        exact Nat.mod_eq_of_lt (show 2 * (t % k) + 1 < N by omega)
      have hnext_act : advanceSeat s.active s.direction 2 =
          ⟨(2 * (t + 1)) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩ := by
        ext
        rw [hdir, advanceSeat_clockwise_val, hact_eq]
        dsimp only
        have h2t1 : 2 * (t + 1) = (2 * (t % k) + 2) + (t / k) * N := by
          calc 2 * (t + 1) = 2 * (k * (t / k) + t % k) + 2 := by rw [Nat.div_add_mod]; ring
            _ = (2 * (t % k) + 2) + (t / k) * N := by rw [hN]; ring
        rw [h2t1, Nat.add_mul_mod_self_right]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [wd4Transition_active]
        exact hnext_act
      · rw [wd4Transition_direction]
        exact hdir
      · rw [wd4Transition_stock, hdraw, List.length_drop]
        omega
      · intro j hj
        have hj_lt_k : j < k := by omega
        rw [evenEndgameQuota_succ hk hj_lt_k, wd4Transition_hands]
        dsimp only
        rw [hdraw, hvictim]
        by_cases hj_eq : j = t % k
        · subst hj_eq
          rcases hodd (t % k) hj with ⟨d₀, hd₀_card, hd₀_hand⟩
          have hne_act : (⟨2 * (t % k) + 1, hj⟩ : Fin N) ≠ s.active := by
            intro h
            have := congrArg Fin.val h
            dsimp at this
            rw [hact_eq] at this
            dsimp at this
            omega
          rw [Function.update_self, Function.update_of_ne hne_act, hd₀_hand]
          refine ⟨d₀ + ↑drawn, ?_, ?_⟩
          · simp [hd₀_card, hdrawn_len]
            ring
          · ac_rfl
        · have hne_vic : (⟨2 * j + 1, hj⟩ : Fin N) ≠ ⟨2 * (t % k) + 1, by omega⟩ := by
            intro h
            have := congrArg Fin.val h
            dsimp at this
            omega
          have hne_act : (⟨2 * j + 1, hj⟩ : Fin N) ≠ s.active := by
            intro h
            have := congrArg Fin.val h
            dsimp at this
            rw [hact_eq] at this
            dsimp at this
            omega
          rw [Function.update_of_ne hne_vic, Function.update_of_ne hne_act]
          rcases hodd j hj with ⟨d₀, hd₀_card, hd₀_hand⟩
          refine ⟨d₀, ?_, hd₀_hand⟩
          simp [hj_eq, hd₀_card]
      · intro j hj
        have hj_lt_k : j < k := by omega
        rw [evenEndgameQuota_succ hk hj_lt_k, wd4Transition_hands]
        dsimp only
        rw [hdraw, hvictim]
        have hne_vic : (⟨2 * j, hj⟩ : Fin N) ≠ ⟨2 * (t % k) + 1, by omega⟩ := by
          intro h
          have := congrArg Fin.val h
          dsimp at this
          omega
        rw [Function.update_of_ne hne_vic]
        by_cases hj_eq : j = t % k
        · subst hj_eq
          have heq_act : (⟨2 * (t % k), hj⟩ : Fin N) = s.active := hact_eq.symm
          have hdiv_le : t / k ≤ h - 1 := (Nat.div_le_iff_le_mul hk).2 (by omega)
          have hq_lt : evenEndgameQuota k t (t % k) < h := by
            simp only [evenEndgameQuota, lt_self_iff_false, ↓reduceIte, add_zero]
            omega
          have hsub : h - evenEndgameQuota k t (t % k) =
              (h - (evenEndgameQuota k t (t % k) + 1)) + 1 := by
            omega
          rw [heq_act, Function.update_self, hact_eq, heven (t % k) hj0,
            hsub, Multiset.replicate_succ, Multiset.erase_cons_head]
          simp
        · have hne_act : (⟨2 * j, hj⟩ : Fin N) ≠ s.active := by
            intro h
            have := congrArg Fin.val h
            dsimp at this
            rw [hact_eq] at this
            dsimp at this
            omega
          rw [Function.update_of_ne hne_act, heven j hj]
          simp [hj_eq]

private theorem multiStep_append {N : ℕ} [NeZero N] {av wd : Bool}
    {t₁ t₂ : ℕ} {s₀ s₁ s₂ : GameState N}
    (h₁ : MultiStep av wd t₁ s₀ s₁) (h₂ : MultiStep av wd t₂ s₁ s₂) :
    MultiStep av wd (t₁ + t₂) s₀ s₂ := by
  induction h₁ with
  | zero s =>
      simpa using h₂
  | succ hstep _ ih =>
      rw [Nat.add_right_comm]
      exact MultiStep.succ hstep (ih h₂)

/-- For even `N = 2 * k` (`1 ≤ k`), `1 ≤ h`, and `4 * ((h - 1) * k + 1) ≤ stock.length`,
at every step `t ≤ (h - 1) * k` there exists a forced-play trajectory from `pureHoardState`
reaching a state satisfying `EvenEndgameInvariant` (`uno.tex`, Proposition 5, lines 162–168). -/
theorem even_players_endgame_invariant_exists {N k h : ℕ} [NeZero N]
    (hN : N = 2 * k) (hk : 1 ≤ k) (hh : 1 ≤ h)
    {stock : List Card} (hstock : 4 * ((h - 1) * k + 1) ≤ stock.length)
    {t : ℕ} (ht : t ≤ (h - 1) * k) :
    ∃ s : GameState N,
      MultiStep false true t (pureHoardState N h stock) s ∧
      EvenEndgameInvariant N k h stock t s := by
  induction t with
  | zero =>
      exact ⟨pureHoardState N h stock, MultiStep.zero _, evenEndgameInvariant_zero stock⟩
  | succ t ih =>
      rcases ih (by omega) with ⟨s, hms, hinv⟩
      have hterm := hinv.not_isTerminal hN hk hh (by omega)
      have hleg := hinv.active_wildDrawFour_legal hN hk hh (by omega)
      have hstep : TurnStep false true s (playCardTransition s .wildDrawFour .red) :=
        TurnStep.play s .wildDrawFour .red hterm hleg (by intro _ _ h; cases h)
      refine ⟨playCardTransition s .wildDrawFour .red, ?_, ?_⟩
      · exact multiStep_append hms (MultiStep.succ hstep (MultiStep.zero _))
      · exact evenEndgameInvariant_step hN hk hh hstock (by omega) hinv hstep

/-- Every state reachable in `t ≤ (h - 1) * k` steps of forced play from `pureHoardState`
satisfies `EvenEndgameInvariant` (`uno.tex`, Proposition 5, lines 162–168). -/
theorem even_players_endgame_invariant_all {N k h : ℕ} [NeZero N]
    (hN : N = 2 * k) (hk : 1 ≤ k) (hh : 1 ≤ h)
    {stock : List Card} (hstock : 4 * ((h - 1) * k + 1) ≤ stock.length)
    {t : ℕ} (ht : t ≤ (h - 1) * k) {s : GameState N}
    (hms : MultiStep false true t (pureHoardState N h stock) s) :
    EvenEndgameInvariant N k h stock t s := by
  induction t generalizing s with
  | zero =>
      cases hms
      exact evenEndgameInvariant_zero stock
  | succ t ih =>
      cases hms with
      | succ hstep hrest =>
          clear ih
          have hgen : ∀ (m : ℕ) (a b : GameState N),
              MultiStep false true m a b →
              ∀ (u : ℕ), u + m ≤ (h - 1) * k →
              EvenEndgameInvariant N k h stock u a →
              EvenEndgameInvariant N k h stock (u + m) b := by
            intro m a b hpath
            induction hpath with
            | zero x =>
                intro u _ hinv
                simpa using hinv
            | @succ m' x y z hxy hyz ih' =>
                intro u hu hinv
                have hinv' := evenEndgameInvariant_step hN hk hh hstock (by omega) hinv hxy
                have hres := ih' (u + 1) (by omega) hinv'
                rw [Nat.add_right_comm] at hres
                exact hres
          have hinv1 := evenEndgameInvariant_step hN hk hh hstock (by omega)
            (evenEndgameInvariant_zero stock) hstep
          have hres := hgen t _ s hrest 1 (by omega) hinv1
          rwa [Nat.add_comm] at hres

/-- In the pure-hoard endgame with an even number of players `N = 2 * k` (`1 ≤ k`) each starting
with `h ≥ 1` Wild Draw Fours and sufficient stock `4 * ((h - 1) * k + 1) ≤ stock.length`,
there exists a forced-play round under the official Wild Draw Four rule of exact length
`T_end = (h - 1) * k + 1`, and no shorter valid round exists (`uno.tex`, Proposition 5,
lines 162–168). -/
theorem even_players_endgame_exact_turns {N k h : ℕ} [NeZero N]
    (hN : N = 2 * k) (hk : 1 ≤ k) (hh : 1 ≤ h)
    {stock : List Card} (hstock : 4 * ((h - 1) * k + 1) ≤ stock.length) :
    (∃ sT : GameState N,
      MultiStep false true ((h - 1) * k + 1) (pureHoardState N h stock) sT ∧
      sT.isTerminal) ∧
    ∀ T : ℕ, T < (h - 1) * k + 1 →
      ∀ sT : GameState N,
        MultiStep false true T (pureHoardState N h stock) sT →
        ¬ sT.isTerminal := by
  refine ⟨?_, ?_⟩
  · set t₀ := (h - 1) * k
    rcases even_players_endgame_invariant_exists hN hk hh hstock (le_rfl : t₀ ≤ t₀) with
      ⟨s₀, hms₀, hinv₀⟩
    have hterm₀ := hinv₀.not_isTerminal hN hk hh le_rfl
    have hleg₀ := hinv₀.active_wildDrawFour_legal hN hk hh le_rfl
    have hstep : TurnStep false true s₀ (playCardTransition s₀ .wildDrawFour .red) :=
      TurnStep.play s₀ .wildDrawFour .red hterm₀ hleg₀ (by intro _ _ h; cases h)
    refine ⟨playCardTransition s₀ .wildDrawFour .red, ?_, ?_⟩
    · exact multiStep_append hms₀ (MultiStep.succ hstep (MultiStep.zero _))
    · refine (GameState.isTerminal_def _).mpr ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, ?_⟩
      rcases hinv₀ with ⟨hact, hdir, hlen, _, heven⟩
      have hmod0 : (2 * t₀) % N = 0 := by
        have : 2 * t₀ = (h - 1) * N := by
          calc 2 * t₀ = 2 * ((h - 1) * k) := rfl
            _ = (h - 1) * N := by rw [hN]; ring
        rw [this, Nat.mul_mod_left]
      have hact0 : s₀.active = ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ := by
        ext
        simp [hact, hmod0]
      have hstock4 : 4 ≤ s₀.stock.length := by omega
      rcases drawFromDeck_four_of_four_le hstock4 with ⟨drawn, _, hdraw⟩
      have hvictim : advanceSeat s₀.active s₀.direction 1 = ⟨1, by omega⟩ := by
        ext
        rw [hdir, advanceSeat_clockwise_val, hact0]
        exact Nat.mod_eq_of_lt (show 1 < N by omega)
      have hne01 : (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N) ≠ ⟨1, by omega⟩ := by
        intro h
        have := congrArg Fin.val h
        simp at this
      have hdiv : t₀ / k = h - 1 := Nat.mul_div_cancel _ hk
      have hmod : t₀ % k = 0 := Nat.mul_mod_left _ _
      have hq0 : evenEndgameQuota k t₀ 0 = h - 1 := by
        simp [evenEndgameQuota, hdiv, hmod]
      have hsub : h - (h - 1) = 0 + 1 := by omega
      rw [wd4Transition_hands]
      dsimp only
      rw [hdraw, hvictim, Function.update_of_ne hne01, hact0, Function.update_self,
        heven 0 (Nat.pos_of_ne_zero (NeZero.ne N)), hq0, hsub,
        Multiset.replicate_succ, Multiset.erase_cons_head]
      simp
  · intro T hT sT hmsT htermT
    have hinvT := even_players_endgame_invariant_all hN hk hh hstock (by omega) hmsT
    exact hinvT.not_isTerminal hN hk hh (by omega) htermT

/-- Asymptotic endgame rate `E = N / 2 = k` for even `N = 2 * k` as `h → ∞`
(`uno.tex`, Proposition 5, line 163). -/
theorem even_players_endgame_rate (k : ℕ) :
    Filter.Tendsto (fun h : ℕ ↦ (((h - 1) * k + 1 : ℕ) : ℝ) / (h : ℝ))
      Filter.atTop (nhds (k : ℝ)) := by
  have hlim : Filter.Tendsto (fun h : ℕ ↦ (k : ℝ) + (1 - (k : ℝ)) / (h : ℝ))
      Filter.atTop (nhds (k : ℝ)) := by
    have hdiv := tendsto_const_nhds (x := (1 - (k : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add hdiv
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with h hh
  have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hh, Nat.cast_one]
  field_simp
  ring

/-- Universal asymptotic round-length limit `T / (N * M) → 53 / 46` for every even number of
players `N = 2 * k` (`1 ≤ k`) (`uno.tex`, Proposition 5, line 163). -/
theorem even_players_total_limit {N k : ℕ} (hN : N = 2 * k) (hk : 1 ≤ k)
    {T_main T_end : ℕ → ℝ}
    (hmain : Filter.Tendsto (fun M : ℕ ↦ T_main M / ((N : ℝ) * M))
      Filter.atTop (nhds (26 / 23)))
    (hend : Filter.Tendsto (fun M : ℕ ↦ T_end M / ((M : ℝ) / 23))
      Filter.atTop (nhds ((N : ℝ) / 2))) :
    Filter.Tendsto (fun M : ℕ ↦ (T_main M + T_end M) / ((N : ℝ) * M))
      Filter.atTop (nhds (53 / 46)) := by
  have hN1 : 1 ≤ N := by omega
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hform := round_length_limit_formula hN1 ((N : ℝ) / 2) hmain hend
  have heq : (26 : ℝ) / 23 + ((N : ℝ) / 2) / (23 * (N : ℝ)) = 53 / 46 := by
    field_simp
    ring
  rwa [heq] at hform

/-! ### Section 5.3: Even-`N` loser average card count (`uno.tex`, line 170) -/

/-- When `N = 2 * k` (`1 ≤ k`, so `2 ≤ N`) and each of the `k` collecting seats ends with `5 * h`
cards where `h = M / 23`, the average number of cards held by the `N - 1` losing seats is
`(5 * N) / (46 * (N - 1)) * M`, which equals `(5 / 23) * M` when `N = 2` (`uno.tex`, line 170). -/
theorem even_players_loser_average_cards {N k : ℕ} (hN : N = 2 * k) (hk : 1 ≤ k) (M : ℝ) :
    let h : ℝ := M / 23
    ((k : ℝ) * (5 * h)) / ((N : ℝ) - 1) = (5 * (N : ℝ)) / (46 * ((N : ℝ) - 1)) * M ∧
      (N = 2 → ((k : ℝ) * (5 * h)) / ((N : ℝ) - 1) = (5 / 23 : ℝ) * M) := by
  have hN_cast : (N : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hN
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by
    have : 2 ≤ N := by omega
    exact_mod_cast this
  have hNm1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · rw [hN_cast]
    have h2k_ne : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  · intro hN2
    have hk1 : k = 1 := by omega
    subst hk1
    have hN2' : N = 2 := by omega
    subst hN2'
    norm_num
    ring

/-! ### Section 6: The 48-strategy configuration space (`\label{sec:games}`, line 223) -/

/-- The five strategy settings defining the 48-strategy family in Section 6 (`uno.tex`, line 223):
- `holdWilds`: hold Wild cards back while a coloured card fits (`2` choices),
- `actionOrder`: play action cards first (`0`), last (`1`), or neither (`2`) (`3` choices),
- `nameMostColour`: name the colour held most (`true`) vs a random colour (`false`) (`2` choices),
- `attackLowHand`: attack the next player with draw cards and Skips when they hold `≤ 2` cards
  (`2` choices),
- `steerMainColour`: prefer cards keeping play in the player's main colour (`2` choices). -/
structure StrategyProfile : Type where
  /-- Hold Wild cards back while a coloured card can be played. -/
  holdWilds : Bool
  /-- Action-card priority (`0` = first, `1` = last, `2` = neither). -/
  actionOrder : Fin 3
  /-- Name the colour held most (`true`) rather than a random colour (`false`). -/
  nameMostColour : Bool
  /-- Attack the next player with draw cards and Skips when they hold at most two cards. -/
  attackLowHand : Bool
  /-- Prefer cards that keep play in the player's main colour. -/
  steerMainColour : Bool
  deriving DecidableEq, Repr

/-- Equivalence between `StrategyProfile` and the 5-tuple of strategy settings
`Bool × Fin 3 × Bool × Bool × Bool`. -/
def StrategyProfile.equivTuple :
    StrategyProfile ≃ Bool × Fin 3 × Bool × Bool × Bool where
  toFun s := (s.holdWilds, s.actionOrder, s.nameMostColour, s.attackLowHand, s.steerMainColour)
  invFun t :=
    { holdWilds := t.1
      actionOrder := t.2.1
      nameMostColour := t.2.2.1
      attackLowHand := t.2.2.2.1
      steerMainColour := t.2.2.2.2 }
  left_inv s := by cases s; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _⟩; rfl

instance instFintypeStrategyProfile : Fintype StrategyProfile :=
  Fintype.ofEquiv (Bool × Fin 3 × Bool × Bool × Bool) StrategyProfile.equivTuple.symm

/-- Uniformly random play (`holdWilds = false`, neutral action order `2`, random colour naming,
no low-hand attack, no main-colour steering), one member of the 48-strategy family
(`uno.tex`, line 223). -/
def uniformRandomStrategy : StrategyProfile where
  holdWilds := false
  actionOrder := 2
  nameMostColour := false
  attackLowHand := false
  steerMainColour := false

/-- The Section 6 strategy family contains `2 × 3 × 2 × 2 × 2 = 48` strategies
(`uno.tex`, line 223). -/
theorem strategyProfile_card : Fintype.card StrategyProfile = 48 := by
  rw [Fintype.card_congr StrategyProfile.equivTuple]
  simp

end

end Papers.arxiv_2610_14076
