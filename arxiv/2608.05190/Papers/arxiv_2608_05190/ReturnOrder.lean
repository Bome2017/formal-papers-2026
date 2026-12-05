module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, Gerard Sayson, "Some
   Generalizations of the Bridge and Torch Problem", arXiv:2608.05190 (v1),
   https://arxiv.org/abs/2608.05190v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05190.CapacityTwo

/-!
# Return-Trip Optimality, Lemma 6 Counterexamples, and Computable Schedule Builder

Analysis of Lemma 6 (`\label{lemma fastest person always returns}`, *"Only the fastest person on R
makes a return trip to L"*) in Section 3 of *"Some Generalizations of the Bridge and Torch
Problem"* (`arXiv:2608.05190v1`), together with a computable schedule builder and verifier.

## Main declarations

- `Papers.arxiv_2608_05190.AllReturnsFastestOnRight`: schedule predicate requiring every
  `right → left` return move to consist only of people of minimum crossing time on the right bank.
- `Papers.arxiv_2608_05190.execMove`, `Papers.arxiv_2608_05190.checkMoves`,
  `Papers.arxiv_2608_05190.scheduleOfCheckMoves`, `Papers.arxiv_2608_05190.buildSchedule`,
  `Papers.arxiv_2608_05190.buildScheduleTo`, `Papers.arxiv_2608_05190.ofCrossingTimes`,
  `Papers.arxiv_2608_05190.buildScheduleFromLists`,
  `Papers.arxiv_2608_05190.checkMovesFromLists`,
  `Papers.arxiv_2608_05190.checkScheduleLists`: computable capacity-`c` schedule verifier and
  constructor converting explicit move lists into `BridgeSchedule` terms with exact total cost.
- `Papers.arxiv_2608_05190.lemma6_counterexample_c2` &
  `Papers.arxiv_2608_05190.lemma6CounterexampleC3`: explicit optimal (`c = 2, n = 4`) and
  cost-`14` (`c = 3, n = 6`) counterexamples showing that not every optimal schedule satisfies
  `AllReturnsFastestOnRight`.
- `Papers.arxiv_2608_05190.optCost_mono_left`,
  `Papers.arxiv_2608_05190.exists_schedule_allReturnsFastestOnRight_le`,
  `Papers.arxiv_2608_05190.exists_optSchedule_fastest_returns`: repaired existential form of
  Lemma 6 holding for all capacities `c` and all `n` under standard Lean axioms.

## Source correspondence

- Section 3, Lemma 6: literal universal statement
  refuted on optimal schedules (`lemma6_counterexample_c2`, `lemma6CounterexampleC3`), repaired in
  existential form (`exists_schedule_allReturnsFastestOnRight_le`,
  `exists_optSchedule_fastest_returns`).

## Formalization Notes

See `README.md#formalization-notes`: the literal statement of Lemma 6 omits the existential
quantifier over optimal schedules and can fail on optimal schedules where a slower fast person
returns before the fastest person.
-/

public section

namespace Papers.arxiv_2608_05190

/-! ### Return-Order Predicate -/

/-- Predicate expressing that every return trip (`right → left`) in a bridge schedule is made
exclusively by people whose crossing time is minimum among all people currently on the right
bank (`Lᶜ`). -/
def AllReturnsFastestOnRight {c n : ℕ} :
    {u v : BridgeState n} → BridgeSchedule c n u v → Prop
  | _, _, .nil _ => True
  | ⟨L, torch⟩, _, .cons A _ rest =>
    (torch = .right → ∀ i ∈ A, ∀ j ∈ Lᶜ, crossingTime i ≤ crossingTime j) ∧
      AllReturnsFastestOnRight rest

@[simp]
theorem allReturnsFastestOnRight_nil {c n : ℕ} (u : BridgeState n) :
    AllReturnsFastestOnRight (BridgeSchedule.nil u : BridgeSchedule c n u u) :=
  trivial

@[simp]
theorem allReturnsFastestOnRight_cons {c n : ℕ} {u v w : BridgeState n}
    (A : Finset (Fin n)) (h : BridgeStep c n u v A) (rest : BridgeSchedule c n v w) :
    AllReturnsFastestOnRight (BridgeSchedule.cons A h rest) ↔
      (u.torch = .right → ∀ i ∈ A, ∀ j ∈ u.leftᶜ, crossingTime i ≤ crossingTime j) ∧
        AllReturnsFastestOnRight rest := by
  cases u
  rfl

/-! ### Computable Schedule Verifier and Constructor -/

/-- Computable single-step transition for a capacity-`c` bridge move by subset `A` from `u`. -/
@[expose] def execMove (c n : ℕ) (u : BridgeState n) (A : Finset (Fin n)) :
    Option (BridgeState n) :=
  match u with
  | ⟨L, .left⟩ =>
    if decide (A ⊆ L) && decide A.Nonempty && decide (A.card ≤ c) then
      some ⟨L \ A, .right⟩
    else none
  | ⟨L, .right⟩ =>
    if decide (A ⊆ Lᶜ) && decide A.Nonempty && decide (A.card ≤ c) then
      some ⟨L ∪ A, .left⟩
    else none

theorem execMove_left {c n : ℕ} (L A : Finset (Fin n)) :
    execMove c n ⟨L, .left⟩ A =
      if decide (A ⊆ L) && decide A.Nonempty && decide (A.card ≤ c) then
        some ⟨L \ A, .right⟩
      else none :=
  rfl

theorem execMove_right {c n : ℕ} (L A : Finset (Fin n)) :
    execMove c n ⟨L, .right⟩ A =
      if decide (A ⊆ Lᶜ) && decide A.Nonempty && decide (A.card ≤ c) then
        some ⟨L ∪ A, .left⟩
      else none :=
  rfl

theorem bridgeStep_of_execMove {c n : ℕ} {u v : BridgeState n} {A : Finset (Fin n)}
    (h : execMove c n u A = some v) : BridgeStep c n u v A := by
  rcases u with ⟨L, torch⟩
  cases torch with
  | left =>
    rw [execMove_left] at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases h
    exact .forward hc.1.1 hc.1.2 hc.2
  | right =>
    rw [execMove_right] at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases h
    exact .backward hc.1.1 hc.1.2 hc.2

theorem execMove_eq_some_iff {c n : ℕ} {u v : BridgeState n} {A : Finset (Fin n)} :
    execMove c n u A = some v ↔ BridgeStep c n u v A := by
  constructor
  · exact bridgeStep_of_execMove
  · intro h
    cases h with
    | @forward L A hsub hne hcap =>
      rw [execMove_left]
      simp [hsub, hne, hcap]
    | @backward L A hsub hne hcap =>
      rw [execMove_right]
      simp [hsub, hne, hcap]

/-- Boolean verifier checking whether a sequence `moves` forms a valid capacity-`c` bridge
schedule from `u` to `v`. -/
@[expose] def checkMoves (c n : ℕ) (u v : BridgeState n) : List (Finset (Fin n)) → Bool
  | [] => decide (u = v)
  | A :: rest =>
    match execMove c n u A with
    | none => false
    | some w => checkMoves c n w v rest

@[simp]
theorem checkMoves_nil (c n : ℕ) (u v : BridgeState n) :
    checkMoves c n u v [] = decide (u = v) :=
  rfl

@[simp]
theorem checkMoves_cons (c n : ℕ) (u v : BridgeState n) (A : Finset (Fin n))
    (rest : List (Finset (Fin n))) :
    checkMoves c n u v (A :: rest) =
      match execMove c n u A with
      | none => false
      | some w => checkMoves c n w v rest :=
  rfl

/-- Construct a `BridgeSchedule c n u v` from a verified move list. -/
def scheduleOfCheckMoves {c n : ℕ} (u v : BridgeState n) :
    (moves : List (Finset (Fin n))) → checkMoves c n u v moves = true → BridgeSchedule c n u v
  | [], h => by
    have huv : u = v := by simpa [checkMoves_nil] using h
    exact huv ▸ .nil u
  | A :: rest, h =>
    match hx : execMove c n u A with
    | none => False.elim (by simp [checkMoves_cons, hx] at h)
    | some w =>
      have hrest : checkMoves c n w v rest = true := by simpa [checkMoves_cons, hx] using h
      .cons A (bridgeStep_of_execMove hx) (scheduleOfCheckMoves w v rest hrest)

theorem scheduleOfCheckMoves_nil {c n : ℕ} {u : BridgeState n}
    (h : checkMoves c n u u [] = true) :
    scheduleOfCheckMoves u u [] h = .nil u := by
  rfl

theorem scheduleOfCheckMoves_cons {c n : ℕ} {u v w : BridgeState n}
    {A : Finset (Fin n)} {rest : List (Finset (Fin n))}
    (hw : execMove c n u A = some w) (hrest : checkMoves c n w v rest = true)
    (h : checkMoves c n u v (A :: rest) = true) :
    scheduleOfCheckMoves u v (A :: rest) h =
      .cons A (bridgeStep_of_execMove hw) (scheduleOfCheckMoves w v rest hrest) := by
  dsimp [scheduleOfCheckMoves]
  split
  · next heq => exact absurd heq (by simp [hw])
  · next w' heq =>
    have hw' : w' = w := Option.some.inj (heq.symm.trans hw)
    subst hw'
    rfl

@[simp]
theorem scheduleOfCheckMoves_cost {c n : ℕ} :
    ∀ (moves : List (Finset (Fin n))) (u v : BridgeState n)
      (h : checkMoves c n u v moves = true),
      (scheduleOfCheckMoves u v moves h).cost = (moves.map moveCost).sum
  | [], u, v, h => by
    have huv : u = v := by simpa [checkMoves_nil] using h
    subst huv
    simp [scheduleOfCheckMoves_nil]
  | A :: rest, u, v, h => by
    have hex : ∃ w, execMove c n u A = some w := by
      cases hx : execMove c n u A with
      | none => simp [checkMoves_cons, hx] at h
      | some w => exact ⟨w, rfl⟩
    rcases hex with ⟨w, hw⟩
    have hrest : checkMoves c n w v rest = true := by simpa [checkMoves_cons, hw] using h
    rw [scheduleOfCheckMoves_cons hw hrest h, BridgeSchedule.cost_cons,
      scheduleOfCheckMoves_cost rest w v hrest]
    simp

/-- Any move list passing `checkMoves` yields a `BridgeSchedule` of total cost
`(moves.map moveCost).sum`. -/
theorem exists_schedule_of_checkMoves {c n : ℕ} {u v : BridgeState n}
    {moves : List (Finset (Fin n))} (h : checkMoves c n u v moves = true) :
    ∃ s : BridgeSchedule c n u v, s.cost = (moves.map moveCost).sum :=
  ⟨scheduleOfCheckMoves u v moves h, scheduleOfCheckMoves_cost moves u v h⟩

/-- Construct a `BridgeSchedule` together with its final state from a list of move subsets,
returning `none` if any move is invalid. -/
def buildSchedule (c n : ℕ) (u : BridgeState n) :
    List (Finset (Fin n)) → Option (Σ v : BridgeState n, BridgeSchedule c n u v)
  | [] => some ⟨u, .nil u⟩
  | A :: rest =>
    match hx : execMove c n u A with
    | none => none
    | some w =>
      match buildSchedule c n w rest with
      | none => none
      | some ⟨v, s⟩ => some ⟨v, .cons A (bridgeStep_of_execMove hx) s⟩

theorem buildSchedule_nil (c n : ℕ) (u : BridgeState n) :
    buildSchedule c n u [] = some ⟨u, .nil u⟩ := by
  dsimp [buildSchedule]

theorem buildSchedule_cost {c n : ℕ} :
    ∀ (moves : List (Finset (Fin n))) {u v : BridgeState n} {s : BridgeSchedule c n u v},
      buildSchedule c n u moves = some ⟨v, s⟩ → s.cost = (moves.map moveCost).sum
  | [], u, v, s, h => by
    simp only [buildSchedule, Option.some.injEq] at h
    cases h
    simp
  | A :: rest, u, v, s, h => by
    dsimp [buildSchedule] at h
    split at h
    · cases h
    · next w hx =>
      split at h
      · cases h
      · next v' s' hrec =>
        simp only [Option.some.injEq] at h
        cases h
        simp [buildSchedule_cost rest hrec]

/-- Construct a `BridgeSchedule c n u v` from a list of move subsets, returning `none` if any
move is invalid or the terminal state does not equal `v`. -/
def buildScheduleTo (c n : ℕ) (u v : BridgeState n) (moves : List (Finset (Fin n))) :
    Option (BridgeSchedule c n u v) :=
  match buildSchedule c n u moves with
  | none => none
  | some ⟨w, s⟩ => if h : w = v then some (h ▸ s) else none

theorem buildScheduleTo_def (c n : ℕ) (u v : BridgeState n) (moves : List (Finset (Fin n))) :
    buildScheduleTo c n u v moves =
      match buildSchedule c n u moves with
      | none => none
      | some ⟨w, s⟩ => if h : w = v then some (h ▸ s) else none := by
  dsimp [buildScheduleTo]
  rfl

theorem buildScheduleTo_cost {c n : ℕ} {u v : BridgeState n} {moves : List (Finset (Fin n))}
    {s : BridgeSchedule c n u v} (h : buildScheduleTo c n u v moves = some s) :
    s.cost = (moves.map moveCost).sum := by
  dsimp [buildScheduleTo] at h
  split at h
  · cases h
  · next w s' hbuild =>
    split_ifs at h with heq
    subst heq
    cases h
    exact buildSchedule_cost moves hbuild

theorem exists_schedule_of_buildScheduleTo {c n : ℕ} {u v : BridgeState n}
    {moves : List (Finset (Fin n))} (h : (buildScheduleTo c n u v moves).isSome = true) :
    ∃ s : BridgeSchedule c n u v, s.cost = (moves.map moveCost).sum := by
  cases hb : buildScheduleTo c n u v moves with
  | none => simp [hb] at h
  | some s => exact ⟨s, buildScheduleTo_cost hb⟩

/-- Convert a list of 1-based crossing times (`1, ..., n`) into a subset of `Fin n`, ignoring
entries outside `{1, ..., n}`. -/
@[expose] def ofCrossingTimes (n : ℕ) (xs : List ℕ) : Finset (Fin n) :=
  xs.foldr (fun x s ↦ if h : 1 ≤ x ∧ x ≤ n then insert ⟨x - 1, by omega⟩ s else s) ∅

/-- Construct a `BridgeSchedule c n u v` from a list of 1-based crossing-time lists. -/
def buildScheduleFromLists (c n : ℕ) (u v : BridgeState n) (moves : List (List ℕ)) :
    Option (BridgeSchedule c n u v) :=
  buildScheduleTo c n u v (moves.map (ofCrossingTimes n))

theorem buildScheduleFromLists_cost {c n : ℕ} {u v : BridgeState n} {moves : List (List ℕ)}
    {s : BridgeSchedule c n u v} (h : buildScheduleFromLists c n u v moves = some s) :
    s.cost = ((moves.map (ofCrossingTimes n)).map moveCost).sum :=
  buildScheduleTo_cost h

/-- Boolean verifier for a schedule given as 1-based crossing-time lists (`1, ..., n`). -/
@[expose] def checkMovesFromLists (c n : ℕ) (u v : BridgeState n)
    (moves : List (List ℕ)) : Bool :=
  checkMoves c n u v (moves.map (ofCrossingTimes n))

/-- Boolean verifier checking both validity of 1-based crossing-time moves and exact total
cost `targetCost`. -/
@[expose] def checkScheduleLists (c n : ℕ) (u v : BridgeState n)
    (moves : List (List ℕ)) (targetCost : ℕ) : Bool :=
  checkMovesFromLists c n u v moves &&
    (((moves.map (ofCrossingTimes n)).map moveCost).sum == targetCost)

theorem checkMovesFromLists_def (c n : ℕ) (u v : BridgeState n) (moves : List (List ℕ)) :
    checkMovesFromLists c n u v moves = checkMoves c n u v (moves.map (ofCrossingTimes n)) :=
  rfl

theorem checkScheduleLists_def (c n : ℕ) (u v : BridgeState n)
    (moves : List (List ℕ)) (targetCost : ℕ) :
    checkScheduleLists c n u v moves targetCost =
      (checkMovesFromLists c n u v moves &&
        (((moves.map (ofCrossingTimes n)).map moveCost).sum == targetCost)) :=
  rfl

theorem exists_schedule_of_lists {c n : ℕ} {u v : BridgeState n} {moves : List (List ℕ)}
    (h : checkMovesFromLists c n u v moves = true) :
    ∃ s : BridgeSchedule c n u v, s.cost = ((moves.map (ofCrossingTimes n)).map moveCost).sum :=
  exists_schedule_of_checkMoves h

theorem exists_schedule_of_checkScheduleLists {c n : ℕ} {u v : BridgeState n}
    {moves : List (List ℕ)} {targetCost : ℕ}
    (h : checkScheduleLists c n u v moves targetCost = true) :
    ∃ s : BridgeSchedule c n u v, s.cost = targetCost := by
  simp only [checkScheduleLists, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨s, hs⟩ := exists_schedule_of_lists h.1
  exact ⟨s, hs.trans h.2⟩

theorem minCrossingTime_le_of_checkScheduleLists {c n targetCost : ℕ}
    {moves : List (List ℕ)}
    (h : checkScheduleLists c n (initialState n) (terminalState n) moves targetCost = true) :
    minCrossingTime c n ≤ targetCost := by
  obtain ⟨s, hs⟩ := exists_schedule_of_checkScheduleLists h
  rw [minCrossingTime_def, ← hs]
  exact optCost_le s

/-! ### Counterexamples to Literal Lemma 6 -/

private lemma not_allReturnsFastestOnRight_of_second_step {c n : ℕ}
    {u₁ u₂ u₃ w : BridgeState n} {A₁ A₂ : Finset (Fin n)}
    (h₁ : BridgeStep c n u₁ u₂ A₁) (h₂ : BridgeStep c n u₂ u₃ A₂)
    (rest : BridgeSchedule c n u₃ w) (ht : u₂.torch = .right)
    (hi : ∃ i ∈ A₂, ∃ j ∈ u₂.leftᶜ, crossingTime j < crossingTime i) :
    ¬ AllReturnsFastestOnRight (.cons A₁ h₁ (.cons A₂ h₂ rest)) := by
  simp only [allReturnsFastestOnRight_cons, ht, forall_true_left]
  rintro ⟨_, h, _⟩
  rcases hi with ⟨i, hiA, j, hjL, hlt⟩
  exact absurd (h i hiA j hjL) (Nat.not_le_of_lt hlt)

/-- Explicit optimal schedule for `n = 4, c = 2` (`{1, 2} → R`, `{2} → L`, `{3, 4} → R`,
`{1} → L`, `{1, 2} → R`): attains total cost `11 = T_2(4)`, while step 2 returns person 2 instead
of the faster person 1 on the right bank. -/
def lemma6CounterexampleC2 : BridgeSchedule 2 4 (initialState 4) (terminalState 4) :=
  scheduleOfCheckMoves (initialState 4) (terminalState 4)
    [{0, 1}, {1}, {2, 3}, {0}, {0, 1}] (by decide)

/-- `lemma6CounterexampleC2` has total crossing time `11`. -/
theorem lemma6CounterexampleC2_cost : lemma6CounterexampleC2.cost = 11 := by
  rw [lemma6CounterexampleC2, scheduleOfCheckMoves_cost]
  decide

/-- `lemma6CounterexampleC2` violates `AllReturnsFastestOnRight` at its second move. -/
theorem not_allReturnsFastestOnRight_lemma6CounterexampleC2 :
    ¬ AllReturnsFastestOnRight lemma6CounterexampleC2 := by
  have hw : execMove 2 4 (initialState 4) {0, 1} =
      some ⟨(initialState 4).left \ {0, 1}, .right⟩ := by
    decide
  have hr1 : checkMoves 2 4 ⟨(initialState 4).left \ {0, 1}, .right⟩ (terminalState 4)
      [{1}, {2, 3}, {0}, {0, 1}] = true := by
    decide
  have hw2 : execMove 2 4 ⟨(initialState 4).left \ {0, 1}, .right⟩ {1} =
      some ⟨((initialState 4).left \ {0, 1}) ∪ {1}, .left⟩ := by
    decide
  have hr2 : checkMoves 2 4 ⟨((initialState 4).left \ {0, 1}) ∪ {1}, .left⟩ (terminalState 4)
      [{2, 3}, {0}, {0, 1}] = true := by
    decide
  rw [lemma6CounterexampleC2, scheduleOfCheckMoves_cons hw hr1, scheduleOfCheckMoves_cons hw2 hr2]
  refine not_allReturnsFastestOnRight_of_second_step _ _ _ rfl ?_
  refine ⟨1, by decide, 0, by decide, ?_⟩
  simp [crossingTime_def]

/-- Optimal capacity-`2` schedule at `n = 4` attaining `minCrossingTime 2 4` while not satisfying
`AllReturnsFastestOnRight`. -/
theorem lemma6_counterexample_c2 :
    ∃ s : BridgeSchedule 2 4 (initialState 4) (terminalState 4),
      s.cost = minCrossingTime 2 4 ∧ ¬ AllReturnsFastestOnRight s := by
  have ht4 : minCrossingTime 2 4 = 11 := by
    have h := minCrossingTime_two_eq (n := 4) (by omega)
    norm_num at h
    omega
  exact ⟨lemma6CounterexampleC2, lemma6CounterexampleC2_cost.trans ht4.symm,
    not_allReturnsFastestOnRight_lemma6CounterexampleC2⟩

/-- Explicit schedule for `n = 6, c = 3` (`{1, 2, 3} → R`, `{2} → L`, `{4, 5, 6} → R`,
`{1} → L`, `{1, 2} → R`): attains total cost `14 = T_3(6)`, while step 2 returns person 2 instead
of the faster person 1 on the right bank. -/
def lemma6CounterexampleC3 : BridgeSchedule 3 6 (initialState 6) (terminalState 6) :=
  scheduleOfCheckMoves (initialState 6) (terminalState 6)
    [{0, 1, 2}, {1}, {3, 4, 5}, {0}, {0, 1}] (by decide)

/-- `lemma6CounterexampleC3` has total crossing time `14`. -/
theorem lemma6CounterexampleC3_cost : lemma6CounterexampleC3.cost = 14 := by
  rw [lemma6CounterexampleC3, scheduleOfCheckMoves_cost]
  decide

/-- `lemma6CounterexampleC3` violates `AllReturnsFastestOnRight` at its second move. -/
theorem not_allReturnsFastestOnRight_lemma6CounterexampleC3 :
    ¬ AllReturnsFastestOnRight lemma6CounterexampleC3 := by
  have hw : execMove 3 6 (initialState 6) {0, 1, 2} =
      some ⟨(initialState 6).left \ {0, 1, 2}, .right⟩ := by
    decide
  have hr1 : checkMoves 3 6 ⟨(initialState 6).left \ {0, 1, 2}, .right⟩ (terminalState 6)
      [{1}, {3, 4, 5}, {0}, {0, 1}] = true := by
    decide
  have hw2 : execMove 3 6 ⟨(initialState 6).left \ {0, 1, 2}, .right⟩ {1} =
      some ⟨((initialState 6).left \ {0, 1, 2}) ∪ {1}, .left⟩ := by
    decide
  have hr2 : checkMoves 3 6 ⟨((initialState 6).left \ {0, 1, 2}) ∪ {1}, .left⟩ (terminalState 6)
      [{3, 4, 5}, {0}, {0, 1}] = true := by
    decide
  rw [lemma6CounterexampleC3, scheduleOfCheckMoves_cons hw hr1, scheduleOfCheckMoves_cons hw2 hr2]
  refine not_allReturnsFastestOnRight_of_second_step _ _ _ rfl ?_
  refine ⟨1, by decide, 0, by decide, ?_⟩
  simp [crossingTime_def]

/-! ### Left-Monotonicity, Return Swapping, and Repaired Lemma 6 -/

private lemma cast_nil_terminal {c n : ℕ} {u : BridgeState n} (h : u = terminalState n) :
    ∃ s : BridgeSchedule c n u (terminalState n), s.cost = 0 := by
  subst h
  exact ⟨.nil _, rfl⟩

private lemma schedule_mono_left_aux {c n : ℕ} {u v : BridgeState n}
    (s : BridgeSchedule c n u v) (hv : v = terminalState n)
    (L₁ : Finset (Fin n)) (b₁ : Bank)
    (hsub : L₁ ⊆ u.left) (hb : b₁ = .right → u.torch = .right) (hne : b₁ = .left → L₁.Nonempty) :
    ∃ s' : BridgeSchedule c n ⟨L₁, b₁⟩ (terminalState n), s'.cost ≤ s.cost := by
  induction s generalizing L₁ b₁ with
  | nil u =>
    subst hv
    have huL : (terminalState n).left = ∅ := by simp [terminalState_def]
    have hL1 : L₁ = ∅ := Finset.subset_empty.mp (huL ▸ hsub)
    cases b₁ with
    | left =>
      obtain ⟨x, hx⟩ := hne rfl
      rw [hL1] at hx
      exact absurd hx (Finset.notMem_empty x)
    | right =>
      have hterm : (⟨L₁, .right⟩ : BridgeState n) = terminalState n := by
        ext x <;> simp [hL1, terminalState_def]
      obtain ⟨s0, hs0⟩ := cast_nil_terminal (c := c) hterm
      exact ⟨s0, hs0 ▸ le_rfl⟩
  | cons A hstep rest ih =>
    cases hstep with
    | @forward L₂ A hAsub hAne hAcap =>
      have hb1 : b₁ = .left := by
        cases b₁ with
        | left => rfl
        | right => cases hb rfl
      subst hb1
      set A₁ := A ∩ L₁
      by_cases hA1 : A₁.Nonempty
      · have hA1_sub : A₁ ⊆ L₁ := Finset.inter_subset_right
        have hA1_cap : A₁.card ≤ c :=
          le_trans (Finset.card_le_card Finset.inter_subset_left) hAcap
        have hstep1 : BridgeStep c n ⟨L₁, .left⟩ ⟨L₁ \ A₁, .right⟩ A₁ :=
          .forward hA1_sub hA1 hA1_cap
        have hsub' : L₁ \ A₁ ⊆ L₂ \ A := by
          intro x hx
          rw [Finset.mem_sdiff] at hx ⊢
          refine ⟨hsub hx.1, fun hxA ↦ hx.2 (Finset.mem_inter.mpr ⟨hxA, hx.1⟩)⟩
        by_cases hL1' : L₁ \ A₁ = ∅
        · have hterm : (⟨L₁ \ A₁, .right⟩ : BridgeState n) = terminalState n := by
            ext x <;> simp [hL1', terminalState_def]
          have hstep1' : BridgeStep c n ⟨L₁, .left⟩ (terminalState n) A₁ := hterm ▸ hstep1
          refine ⟨.cons A₁ hstep1' (.nil (terminalState n)), ?_⟩
          simp only [BridgeSchedule.cost_cons, BridgeSchedule.cost_nil, Nat.add_zero]
          exact le_trans (moveCost_mono Finset.inter_subset_left) (Nat.le_add_right _ _)
        · obtain ⟨rest', hrest'⟩ :=
            ih hv (L₁ \ A₁) .right hsub' (fun _ ↦ rfl) (fun h ↦ by cases h)
          refine ⟨.cons A₁ hstep1 rest', ?_⟩
          simp only [BridgeSchedule.cost_cons]
          exact Nat.add_le_add (moveCost_mono Finset.inter_subset_left) hrest'
      · rw [Finset.not_nonempty_iff_eq_empty] at hA1
        have hsub' : L₁ ⊆ L₂ \ A := by
          intro x hx
          refine Finset.mem_sdiff.mpr ⟨hsub hx, fun hxA ↦ ?_⟩
          have hx_inter : x ∈ A₁ := Finset.mem_inter.mpr ⟨hxA, hx⟩
          rw [hA1] at hx_inter
          exact Finset.notMem_empty x hx_inter
        obtain ⟨s', hs'⟩ := ih hv L₁ .left hsub' (fun h ↦ by cases h) hne
        exact ⟨s', le_trans hs' (by simp)⟩
    | @backward L₂ A hAsub hAne hAcap =>
      cases b₁ with
      | left =>
        have hsub' : L₁ ⊆ L₂ ∪ A := Finset.Subset.trans hsub Finset.subset_union_left
        obtain ⟨s', hs'⟩ := ih hv L₁ .left hsub' (fun h ↦ by cases h) hne
        exact ⟨s', le_trans hs' (by simp)⟩
      | right =>
        by_cases hL1 : L₁ = ∅
        · have hterm : (⟨L₁, .right⟩ : BridgeState n) = terminalState n := by
            ext x <;> simp [hL1, terminalState_def]
          obtain ⟨s0, hs0⟩ := cast_nil_terminal (c := c) hterm
          exact ⟨s0, hs0 ▸ Nat.zero_le _⟩
        · have hAsub1 : A ⊆ L₁ᶜ := by
            intro x hx
            exact Finset.mem_compl.mpr fun hx1 ↦ Finset.mem_compl.mp (hAsub hx) (hsub hx1)
          have hstep1 : BridgeStep c n ⟨L₁, .right⟩ ⟨L₁ ∪ A, .left⟩ A :=
            .backward hAsub1 hAne hAcap
          have hsub' : L₁ ∪ A ⊆ L₂ ∪ A := Finset.union_subset_union_left hsub
          have hne' : (L₁ ∪ A).Nonempty := hAne.mono Finset.subset_union_right
          obtain ⟨rest', hrest'⟩ :=
            ih hv (L₁ ∪ A) .left hsub' (fun h ↦ by cases h) (fun _ ↦ hne')
          refine ⟨.cons A hstep1 rest', ?_⟩
          simp only [BridgeSchedule.cost_cons]
          exact Nat.add_le_add_left hrest' _

/-- Left-bank monotonicity on schedules to `terminalState n`: if `L₁ ⊆ L₂` and the starting
state `⟨L₁, b₁⟩` is valid (`b₁ = .right → b₂ = .right`, and `b₁ = .left → L₁.Nonempty`), any
schedule from `⟨L₂, b₂⟩` to `terminalState n` yields a schedule from `⟨L₁, b₁⟩` to
`terminalState n` of no greater cost. -/
theorem schedule_mono_left {c n : ℕ}
    {u : BridgeState n} (s : BridgeSchedule c n u (terminalState n))
    (L₁ : Finset (Fin n)) (b₁ : Bank)
    (hsub : L₁ ⊆ u.left) (hb : b₁ = .right → u.torch = .right) (hne : b₁ = .left → L₁.Nonempty) :
    ∃ s' : BridgeSchedule c n ⟨L₁, b₁⟩ (terminalState n), s'.cost ≤ s.cost :=
  schedule_mono_left_aux s rfl L₁ b₁ hsub hb hne

/-- Monotonicity of `optCost` with respect to the left bank when the target is `terminalState n`,
the starting state `⟨L₁, b⟩` is valid (`b = .left → L₁.Nonempty`), and a schedule exists from
`⟨L₂, b⟩`. -/
theorem optCost_mono_left {c n : ℕ} {L₁ L₂ : Finset (Fin n)} {b : Bank}
    (hsub : L₁ ⊆ L₂) (hL₁ : b = .left → L₁.Nonempty)
    (hne : Nonempty (BridgeSchedule c n ⟨L₂, b⟩ (terminalState n))) :
    optCost c n ⟨L₁, b⟩ (terminalState n) ≤ optCost c n ⟨L₂, b⟩ (terminalState n) := by
  apply le_optCost_of_forall hne
  intro t
  obtain ⟨t', ht'⟩ := schedule_mono_left t L₁ b hsub (fun h ↦ h) hL₁
  exact le_trans (optCost_le t') ht'

private def swapFn {n : ℕ} (p a : Fin n) (x : Fin n) : Fin n :=
  if x = p then a else if x = a then p else x

private lemma swapFn_involutive {n : ℕ} (p a : Fin n) (x : Fin n) :
    swapFn p a (swapFn p a x) = x := by
  dsimp [swapFn]
  split_ifs <;> simp_all

private lemma swapFn_self_left {n : ℕ} (p a : Fin n) : swapFn p a p = a := by
  simp [swapFn]

private lemma swapFn_self_right {n : ℕ} (p a : Fin n) : swapFn p a a = p := by
  dsimp [swapFn]
  split_ifs with h1 h2
  · exact h1
  · rfl
  · exact absurd rfl h2

private lemma mem_image_swapFn_iff {n : ℕ} (p a : Fin n) (S : Finset (Fin n)) (x : Fin n) :
    x ∈ S.image (swapFn p a) ↔ swapFn p a x ∈ S := by
  constructor
  · intro hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨y, hy, rfl⟩
    simpa [swapFn_involutive] using hy
  · intro hx
    exact Finset.mem_image.mpr ⟨swapFn p a x, hx, swapFn_involutive p a x⟩

private lemma moveCost_image_swapFn_le {n : ℕ} {p a : Fin n}
    (hle : crossingTime p ≤ crossingTime a) {M : Finset (Fin n)} (hp : p ∉ M) :
    moveCost (M.image (swapFn p a)) ≤ moveCost M := by
  rw [moveCost_le_iff]
  intro y hy
  rw [Finset.mem_image] at hy
  rcases hy with ⟨x, hx, rfl⟩
  have hxp : x ≠ p := fun h ↦ hp (h ▸ hx)
  have hle_x : crossingTime (swapFn p a x) ≤ crossingTime x := by
    dsimp [swapFn]
    split_ifs with h1 h2
    · exact False.elim (hxp h1)
    · rw [h2]
      exact hle
    · exact le_rfl
  exact le_trans hle_x (crossingTime_le_moveCost hx)

/-- Return-swap simulation lemma: when `p₀ ∉ u.left` (`p₀ ≠ a₀`,
`crossingTime p₀ ≤ crossingTime a₀`) and `L₁ ⊆ u.left.image (swapFn p₀ a₀)`, any schedule `s`
from `u` to `terminalState n` induces a schedule `s'` from `⟨L₁, b₁⟩` to `terminalState n`
satisfying `s'.cost + crossingTime p₀ ≤ s.cost + crossingTime a₀`. -/
private lemma schedule_return_swap_aux {c n : ℕ} {p₀ a₀ : Fin n}
    (hpne : p₀ ≠ a₀) (hple : crossingTime p₀ ≤ crossingTime a₀)
    {u v : BridgeState n} (s : BridgeSchedule c n u v) (hv : v = terminalState n)
    (L₁ : Finset (Fin n)) (b₁ : Bank)
    (hsub : L₁ ⊆ u.left.image (swapFn p₀ a₀)) (hb : b₁ = .right → u.torch = .right)
    (hne : b₁ = .left → L₁.Nonempty) (hpnot : p₀ ∉ u.left) :
    ∃ s' : BridgeSchedule c n ⟨L₁, b₁⟩ (terminalState n),
      s'.cost + crossingTime p₀ ≤ s.cost + crossingTime a₀ := by
  induction s generalizing L₁ b₁ with
  | nil u =>
    subst hv
    have huL : (terminalState n).left = ∅ := by simp [terminalState_def]
    have hL1 : L₁ = ∅ := by
      rw [huL, Finset.image_empty] at hsub
      exact Finset.subset_empty.mp hsub
    cases b₁ with
    | left =>
      obtain ⟨x, hx⟩ := hne rfl
      rw [hL1] at hx
      exact absurd hx (Finset.notMem_empty x)
    | right =>
      have hterm : (⟨L₁, .right⟩ : BridgeState n) = terminalState n := by
        ext x <;> simp [hL1, terminalState_def]
      obtain ⟨s0, hs0⟩ := cast_nil_terminal (c := c) hterm
      refine ⟨s0, ?_⟩
      rw [hs0, BridgeSchedule.cost_nil]
      omega
  | cons M hstep rest ih =>
    cases hstep with
    | @forward L₂ M hMsub hMne hMcap =>
      have hb1 : b₁ = .left := by
        cases b₁ with
        | left => rfl
        | right => cases hb rfl
      subst hb1
      have hpM : p₀ ∉ M := fun hm ↦ hpnot (hMsub hm)
      set Mσ := M.image (swapFn p₀ a₀)
      set M₁ := Mσ ∩ L₁
      have hcost_Mσ : moveCost Mσ ≤ moveCost M := moveCost_image_swapFn_le hple hpM
      have hpnot' : p₀ ∉ L₂ \ M := fun hm ↦ hpnot (Finset.mem_sdiff.mp hm).1
      by_cases hM1 : M₁.Nonempty
      · have hM1_sub : M₁ ⊆ L₁ := Finset.inter_subset_right
        have hM1_cap : M₁.card ≤ c :=
          le_trans (Finset.card_le_card Finset.inter_subset_left)
            (le_trans Finset.card_image_le hMcap)
        have hstep1 : BridgeStep c n ⟨L₁, .left⟩ ⟨L₁ \ M₁, .right⟩ M₁ :=
          .forward hM1_sub hM1 hM1_cap
        have hsub' : L₁ \ M₁ ⊆ (L₂ \ M).image (swapFn p₀ a₀) := by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          rw [mem_image_swapFn_iff, Finset.mem_sdiff]
          have hxL2 : swapFn p₀ a₀ x ∈ L₂ := (mem_image_swapFn_iff p₀ a₀ L₂ x).mp (hsub hx.1)
          refine ⟨hxL2, fun hxM ↦ hx.2 (Finset.mem_inter.mpr ⟨?_, hx.1⟩)⟩
          exact (mem_image_swapFn_iff p₀ a₀ M x).mpr hxM
        obtain ⟨rest', hrest'⟩ :=
          ih hv (L₁ \ M₁) .right hsub' (fun _ ↦ rfl) (fun h ↦ by cases h) hpnot'
        refine ⟨.cons M₁ hstep1 rest', ?_⟩
        have hcost_M1 : moveCost M₁ ≤ moveCost M :=
          le_trans (moveCost_mono Finset.inter_subset_left) hcost_Mσ
        simp only [BridgeSchedule.cost_cons]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hM1
        have hsub' : L₁ ⊆ (L₂ \ M).image (swapFn p₀ a₀) := by
          intro x hx
          rw [mem_image_swapFn_iff, Finset.mem_sdiff]
          refine ⟨(mem_image_swapFn_iff p₀ a₀ L₂ x).mp (hsub hx), fun hxM ↦ ?_⟩
          have hxm : x ∈ M₁ := Finset.mem_inter.mpr ⟨(mem_image_swapFn_iff p₀ a₀ M x).mpr hxM, hx⟩
          rw [hM1] at hxm
          exact Finset.notMem_empty x hxm
        obtain ⟨s', hs'⟩ :=
          ih hv L₁ .left hsub' (fun h ↦ by cases h) hne hpnot'
        exact ⟨s', le_trans hs' (by simp)⟩
    | @backward L₂ M hMsub hMne hMcap =>
      by_cases hpM : p₀ ∈ M
      · have hsub_after : L₁ ⊆ L₂ ∪ M := by
          intro x hx
          have hx' : swapFn p₀ a₀ x ∈ L₂ := (mem_image_swapFn_iff p₀ a₀ L₂ x).mp (hsub hx)
          by_cases hxp : x = p₀
          · exact Finset.mem_union_right L₂ (hxp ▸ hpM)
          · by_cases hxa : x = a₀
            · subst hxa
              rw [swapFn_self_right] at hx'
              exact absurd hx' hpnot
            · have hfix : swapFn p₀ a₀ x = x := by
                dsimp [swapFn]
                simp [hxp, hxa]
              rw [hfix] at hx'
              exact Finset.mem_union_left M hx'
        have ha_not_L1 : a₀ ∉ L₁ := by
          intro ha
          have ha' := (mem_image_swapFn_iff p₀ a₀ L₂ a₀).mp (hsub ha)
          rw [swapFn_self_right] at ha'
          exact hpnot ha'
        cases b₁ with
        | left =>
          obtain ⟨s', hs'⟩ :=
            schedule_mono_left_aux rest hv L₁ .left hsub_after (fun h ↦ by cases h) hne
          refine ⟨s', ?_⟩
          simp only [BridgeSchedule.cost_cons]
          omega
        | right =>
          by_cases hL1 : L₁ = ∅
          · have hterm : (⟨L₁, .right⟩ : BridgeState n) = terminalState n := by
              ext x <;> simp [hL1, terminalState_def]
            obtain ⟨s0, hs0⟩ := cast_nil_terminal (c := c) hterm
            refine ⟨s0, ?_⟩
            rw [hs0, Nat.zero_add]
            omega
          · set M₁ := M \ L₁
            by_cases hM1 : M₁.Nonempty
            · have hM1_sub : M₁ ⊆ L₁ᶜ := fun x hx ↦
                Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
              have hM1_cap : M₁.card ≤ c :=
                le_trans (Finset.card_le_card Finset.sdiff_subset) hMcap
              have hstep1 : BridgeStep c n ⟨L₁, .right⟩ ⟨L₁ ∪ M₁, .left⟩ M₁ :=
                .backward hM1_sub hM1 hM1_cap
              have hsub' : L₁ ∪ M₁ ⊆ L₂ ∪ M :=
                Finset.union_subset hsub_after (Finset.Subset.trans Finset.sdiff_subset
                  Finset.subset_union_right)
              obtain ⟨rest', hrest'⟩ :=
                schedule_mono_left_aux rest hv (L₁ ∪ M₁) .left hsub' (fun h ↦ by cases h)
                  (fun _ ↦ hM1.mono Finset.subset_union_right)
              refine ⟨.cons M₁ hstep1 rest', ?_⟩
              have hcost1 : moveCost M₁ ≤ moveCost M := moveCost_mono Finset.sdiff_subset
              simp only [BridgeSchedule.cost_cons]
              omega
            · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hM1
              have ha_L2 : a₀ ∈ L₂ := by
                have hp1 : p₀ ∈ L₁ := hM1 hpM
                have hp2 := (mem_image_swapFn_iff p₀ a₀ L₂ p₀).mp (hsub hp1)
                rwa [swapFn_self_left] at hp2
              have ha_sub : ({a₀} : Finset (Fin n)) ⊆ L₁ᶜ := by
                intro x hx
                rw [Finset.mem_singleton.mp hx]
                exact Finset.mem_compl.mpr ha_not_L1
              have h1c : ({a₀} : Finset (Fin n)).card ≤ c := by
                have := hMne.card_pos
                simpa using le_trans this hMcap
              have hstep1 : BridgeStep c n ⟨L₁, .right⟩ ⟨L₁ ∪ {a₀}, .left⟩ {a₀} :=
                .backward ha_sub ⟨a₀, Finset.mem_singleton_self a₀⟩ h1c
              have hsub' : L₁ ∪ {a₀} ⊆ L₂ ∪ M := by
                refine Finset.union_subset hsub_after ?_
                intro x hx
                rw [Finset.mem_singleton.mp hx]
                exact Finset.mem_union_left M ha_L2
              obtain ⟨rest', hrest'⟩ :=
                schedule_mono_left_aux rest hv (L₁ ∪ {a₀}) .left hsub' (fun h ↦ by cases h)
                  (fun _ ↦ ⟨a₀, Finset.mem_union_right L₁ (Finset.mem_singleton_self a₀)⟩)
              refine ⟨.cons {a₀} hstep1 rest', ?_⟩
              have hp_le_M : crossingTime p₀ ≤ moveCost M := crossingTime_le_moveCost hpM
              simp only [BridgeSchedule.cost_cons, moveCost_singleton]
              omega
      · set Mσ := M.image (swapFn p₀ a₀)
        have hcost_Mσ : moveCost Mσ ≤ moveCost M := moveCost_image_swapFn_le hple hpM
        have hMσ_ne : Mσ.Nonempty := hMne.image _
        have hMσ_cap : Mσ.card ≤ c := le_trans Finset.card_image_le hMcap
        have hpnot' : p₀ ∉ L₂ ∪ M := by
          rw [Finset.mem_union]
          tauto
        cases b₁ with
        | left =>
          have hsub' : L₁ ⊆ (L₂ ∪ M).image (swapFn p₀ a₀) := by
            rw [Finset.image_union]
            exact Finset.Subset.trans hsub Finset.subset_union_left
          obtain ⟨s', hs'⟩ :=
            ih hv L₁ .left hsub' (fun h ↦ by cases h) hne hpnot'
          exact ⟨s', le_trans hs' (by simp)⟩
        | right =>
          by_cases hL1 : L₁ = ∅
          · have hterm : (⟨L₁, .right⟩ : BridgeState n) = terminalState n := by
              ext x <;> simp [hL1, terminalState_def]
            obtain ⟨s0, hs0⟩ := cast_nil_terminal (c := c) hterm
            refine ⟨s0, ?_⟩
            rw [hs0, Nat.zero_add]
            omega
          · have hMσ_sub : Mσ ⊆ L₁ᶜ := by
              intro x hx
              rw [Finset.mem_compl]
              intro hx1
              have h1 := (mem_image_swapFn_iff p₀ a₀ L₂ x).mp (hsub hx1)
              have h2 := (mem_image_swapFn_iff p₀ a₀ M x).mp hx
              exact Finset.mem_compl.mp (hMsub h2) h1
            have hstep1 : BridgeStep c n ⟨L₁, .right⟩ ⟨L₁ ∪ Mσ, .left⟩ Mσ :=
              .backward hMσ_sub hMσ_ne hMσ_cap
            have hsub' : L₁ ∪ Mσ ⊆ (L₂ ∪ M).image (swapFn p₀ a₀) := by
              rw [Finset.image_union]
              exact Finset.union_subset_union_left hsub
            obtain ⟨rest', hrest'⟩ :=
              ih hv (L₁ ∪ Mσ) .left hsub' (fun h ↦ by cases h)
                (fun _ ↦ hMσ_ne.mono Finset.subset_union_right) hpnot'
            refine ⟨.cons Mσ hstep1 rest', ?_⟩
            simp only [BridgeSchedule.cost_cons]
            omega

private lemma schedule_return_swap {c n : ℕ} {p₀ a₀ : Fin n}
    (hpne : p₀ ≠ a₀) (hple : crossingTime p₀ ≤ crossingTime a₀)
    {u : BridgeState n} (s : BridgeSchedule c n u (terminalState n))
    (L₁ : Finset (Fin n)) (b₁ : Bank)
    (hsub : L₁ ⊆ u.left.image (swapFn p₀ a₀)) (hb : b₁ = .right → u.torch = .right)
    (hne : b₁ = .left → L₁.Nonempty) (hpnot : p₀ ∉ u.left) :
    ∃ s' : BridgeSchedule c n ⟨L₁, b₁⟩ (terminalState n),
      s'.cost + crossingTime p₀ ≤ s.cost + crossingTime a₀ :=
  schedule_return_swap_aux hpne hple s rfl L₁ b₁ hsub hb hne hpnot

private lemma exists_schedule_replace_return {c n : ℕ} {L A : Finset (Fin n)}
    (hsub : A ⊆ Lᶜ) (hne : A.Nonempty) (hLc : Lᶜ.Nonempty)
    (rest : BridgeSchedule c n ⟨L ∪ A, .left⟩ (terminalState n)) :
    ∃ s₁ : BridgeSchedule c n ⟨insert (Lᶜ.min' hLc) L, .left⟩ (terminalState n),
      crossingTime (Lᶜ.min' hLc) + s₁.cost ≤ moveCost A + rest.cost := by
  obtain ⟨a₀, ha₀⟩ := hne
  set p₀ := Lᶜ.min' hLc
  have hp₀_mem : p₀ ∈ Lᶜ := Finset.min'_mem Lᶜ hLc
  have hp₀_not_L : p₀ ∉ L := Finset.mem_compl.mp hp₀_mem
  have hp₀_le_a₀ : crossingTime p₀ ≤ crossingTime a₀ :=
    strictMono_crossingTime.monotone (Finset.min'_le Lᶜ a₀ (hsub ha₀))
  have ha₀_le_A : crossingTime a₀ ≤ moveCost A := crossingTime_le_moveCost ha₀
  have hne1 : (insert p₀ L).Nonempty := ⟨p₀, Finset.mem_insert_self p₀ L⟩
  by_cases hp₀A : p₀ ∈ A
  · have hsub1 : insert p₀ L ⊆ L ∪ A := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxL
      · exact Finset.mem_union_right L hp₀A
      · exact Finset.mem_union_left A hxL
    obtain ⟨s₁, hs₁⟩ :=
      schedule_mono_left rest (insert p₀ L) .left hsub1 (fun h ↦ by cases h) (fun _ ↦ hne1)
    exact ⟨s₁, by omega⟩
  · have hpne : p₀ ≠ a₀ := fun h ↦ hp₀A (h ▸ ha₀)
    have hp₀_not_LA : p₀ ∉ L ∪ A := by
      rw [Finset.mem_union]
      exact not_or.mpr ⟨hp₀_not_L, hp₀A⟩
    have hsub1 : insert p₀ L ⊆ (L ∪ A).image (swapFn p₀ a₀) := by
      intro x hx
      rw [mem_image_swapFn_iff, Finset.mem_union]
      rcases Finset.mem_insert.mp hx with rfl | hxL
      · rw [swapFn_self_left]
        exact Or.inr ha₀
      · have hxp : x ≠ p₀ := fun h ↦ hp₀_not_L (h ▸ hxL)
        have hxa : x ≠ a₀ := fun h ↦ Finset.mem_compl.mp (hsub ha₀) (h ▸ hxL)
        have hfix : swapFn p₀ a₀ x = x := by
          dsimp [swapFn]
          simp [hxp, hxa]
        rw [hfix]
        exact Or.inl hxL
    obtain ⟨s₁, hs₁⟩ :=
      schedule_return_swap hpne hp₀_le_a₀ rest (insert p₀ L) .left hsub1
        (fun h ↦ by cases h) (fun _ ↦ hne1) hp₀_not_LA
    exact ⟨s₁, by omega⟩

private lemma exists_schedule_allReturnsFastestOnRight_le_aux {c n : ℕ} :
    ∀ k : ℕ, ∀ {u : BridgeState n} (s : BridgeSchedule c n u (terminalState n)),
      s.cost ≤ k →
      ∃ s' : BridgeSchedule c n u (terminalState n),
        s'.cost ≤ s.cost ∧ AllReturnsFastestOnRight s' := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u s hs_le
    cases s with
    | nil => exact ⟨.nil _, le_rfl, by simp⟩
    | cons A hstep rest =>
      obtain ⟨a₀, ha₀⟩ := hstep.nonempty
      have hA_pos : 1 ≤ moveCost A :=
        le_trans (crossingTime_pos a₀) (crossingTime_le_moveCost ha₀)
      have hrest_lt : rest.cost < k := by
        simp only [BridgeSchedule.cost_cons] at hs_le
        omega
      cases hstep with
      | @forward L A hsub hne hcap =>
        obtain ⟨rest', hrest'_le, hrest'_fast⟩ := ih rest.cost hrest_lt rest le_rfl
        refine ⟨.cons A (.forward hsub hne hcap) rest', ?_, ?_⟩
        · simp only [BridgeSchedule.cost_cons]
          omega
        · simpa using hrest'_fast
      | @backward L A hsub hne hcap =>
        have hLc : Lᶜ.Nonempty := ⟨a₀, hsub ha₀⟩
        set p₀ := Lᶜ.min' hLc
        have hp₀_mem : p₀ ∈ Lᶜ := Finset.min'_mem Lᶜ hLc
        have hp₀_min : ∀ j ∈ Lᶜ, crossingTime p₀ ≤ crossingTime j := fun j hj ↦
          strictMono_crossingTime.monotone (Finset.min'_le Lᶜ j hj)
        obtain ⟨s₁, hs₁⟩ := exists_schedule_replace_return hsub hne hLc rest
        have hs₁_lt : s₁.cost < k := by
          have hp_pos : 1 ≤ crossingTime p₀ := crossingTime_pos p₀
          simp only [BridgeSchedule.cost_cons] at hs_le
          dsimp only [p₀] at hp_pos hs₁ ⊢
          omega
        obtain ⟨s₂, hs₂_le, hs₂_fast⟩ := ih s₁.cost hs₁_lt s₁ le_rfl
        have h1c : ({p₀} : Finset (Fin n)).card ≤ c := by
          have := hne.card_pos
          simpa using le_trans this hcap
        have hp₀_sub : ({p₀} : Finset (Fin n)) ⊆ Lᶜ := Finset.singleton_subset_iff.mpr hp₀_mem
        have hstep₀ : BridgeStep c n ⟨L, .right⟩ ⟨insert p₀ L, .left⟩ {p₀} := by
          simpa [Finset.union_singleton] using
            (BridgeStep.backward hp₀_sub ⟨p₀, Finset.mem_singleton_self p₀⟩ h1c)
        refine ⟨.cons {p₀} hstep₀ s₂, ?_, ?_⟩
        · simp only [BridgeSchedule.cost_cons, moveCost_singleton]
          dsimp only [p₀] at hs₁ ⊢
          omega
        · rw [allReturnsFastestOnRight_cons]
          refine ⟨fun _ i hi j hj ↦ ?_, hs₂_fast⟩
          rw [Finset.mem_singleton.mp hi]
          exact hp₀_min j hj

/-- For every capacity `c`, `n`, starting state `u`, and schedule `s` from `u` to
`terminalState n`, there exists a schedule `s'` from `u` to `terminalState n` with
`s'.cost ≤ s.cost` and `AllReturnsFastestOnRight s'`. -/
theorem exists_schedule_allReturnsFastestOnRight_le {c n : ℕ} {u : BridgeState n}
    (s : BridgeSchedule c n u (terminalState n)) :
    ∃ s' : BridgeSchedule c n u (terminalState n),
      s'.cost ≤ s.cost ∧ AllReturnsFastestOnRight s' :=
  exists_schedule_allReturnsFastestOnRight_le_aux s.cost s le_rfl

/-- Whenever a capacity-`c` schedule exists from `initialState n` to `terminalState n`, there
exists an optimal schedule of cost `minCrossingTime c n` whose every return trip uses only the
fastest person on the right bank. -/
theorem exists_optSchedule_fastest_returns {c n : ℕ}
    (hne : Nonempty (BridgeSchedule c n (initialState n) (terminalState n))) :
    ∃ s : BridgeSchedule c n (initialState n) (terminalState n),
      s.cost = minCrossingTime c n ∧ AllReturnsFastestOnRight s := by
  rw [minCrossingTime_def]
  obtain ⟨s₀, hs₀⟩ := exists_optSchedule hne
  obtain ⟨s, hle, hfast⟩ := exists_schedule_allReturnsFastestOnRight_le s₀
  exact ⟨s, le_antisymm (hs₀ ▸ hle) (optCost_le s), hfast⟩

private lemma exists_schedule_of_left_nonempty {c n : ℕ} (hc : 2 ≤ c) :
    ∀ L : Finset (Fin n), L.Nonempty →
      Nonempty (BridgeSchedule c n ⟨L, .left⟩ (terminalState n))
  | L, hne => by
    rcases Nat.lt_or_ge L.card 2 with hlt | hge
    · have hcard1 : L.card = 1 := by
        have := hne.card_pos
        omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
      subst hx
      have hterm : (⟨{x} \ {x}, .right⟩ : BridgeState n) = terminalState n := by
        ext y <;> simp [terminalState_def]
      exact ⟨.cons {x} (hterm ▸ .forward Finset.Subset.rfl ⟨x, Finset.mem_singleton_self x⟩
        (by simpa using Nat.le_trans (by decide : 1 ≤ 2) hc)) (.nil _)⟩
    · obtain ⟨x, hx⟩ := hne
      have hne_erase : (L.erase x).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hx]
        omega
      obtain ⟨y, hy⟩ := hne_erase
      have hyL : y ∈ L := Finset.mem_of_mem_erase hy
      have hyx : y ≠ x := Finset.ne_of_mem_erase hy
      have hpair_sub : ({x, y} : Finset (Fin n)) ⊆ L := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hx
        · rw [Finset.mem_singleton.mp hz']
          exact hyL
      have hpair_card : ({x, y} : Finset (Fin n)).card ≤ c := by
        have h2 : ({x, y} : Finset (Fin n)).card = 2 := Finset.card_pair hyx.symm
        omega
      have hstep1 : BridgeStep c n ⟨L, .left⟩ ⟨L \ {x, y}, .right⟩ {x, y} :=
        .forward hpair_sub ⟨x, Finset.mem_insert_self x {y}⟩ hpair_card
      have hx_sub : ({x} : Finset (Fin n)) ⊆ (L \ {x, y})ᶜ := by
        intro z hz
        rw [Finset.mem_singleton.mp hz, Finset.mem_compl, Finset.mem_sdiff]
        intro h
        exact h.2 (Finset.mem_insert_self x {y})
      have hstep2 : BridgeStep c n ⟨L \ {x, y}, .right⟩ ⟨(L \ {x, y}) ∪ {x}, .left⟩ {x} :=
        .backward hx_sub ⟨x, Finset.mem_singleton_self x⟩
          (by simpa using Nat.le_trans (by decide : 1 ≤ 2) hc)
      have heq_erase : (L \ {x, y}) ∪ {x} = L.erase y := by
        ext z
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_erase]
        by_cases hzx : z = x
        · subst hzx
          simp [hx, hyx.symm]
        · simp only [hzx, or_false, false_or]
          tauto
      have hcard_lt : (L.erase y).card < L.card := by
        rw [Finset.card_erase_of_mem hyL]
        omega
      obtain ⟨rest⟩ := exists_schedule_of_left_nonempty hc (L.erase y)
        ⟨x, Finset.mem_erase.mpr ⟨hyx.symm, hx⟩⟩
      exact ⟨.cons {x, y} hstep1 (.cons {x} (heq_erase ▸ hstep2) rest)⟩
termination_by L => L.card

/-- Whenever bridge capacity `c ≥ 2` and `n ≥ 1`, a valid schedule exists from `initialState n`
to `terminalState n`. -/
theorem nonempty_bridgeSchedule_of_two_le {c n : ℕ} (hc : 2 ≤ c) (hn : 1 ≤ n) :
    Nonempty (BridgeSchedule c n (initialState n) (terminalState n)) := by
  have hne : (initialState n).left.Nonempty := ⟨⟨0, hn⟩, by simp [initialState_def]⟩
  have heq : (⟨(initialState n).left, .left⟩ : BridgeState n) = initialState n := by
    ext x <;> rfl
  exact heq ▸ exists_schedule_of_left_nonempty hc _ hne

/-- For every `c ≥ 2` and `n ≥ 1`, there exists an optimal schedule of cost `minCrossingTime c n`
whose every return trip uses only the fastest person on the right bank. -/
theorem exists_optSchedule_fastest_returns_of_two_le {c n : ℕ} (hc : 2 ≤ c) (hn : 1 ≤ n) :
    ∃ s : BridgeSchedule c n (initialState n) (terminalState n),
      s.cost = minCrossingTime c n ∧ AllReturnsFastestOnRight s :=
  exists_optSchedule_fastest_returns (nonempty_bridgeSchedule_of_two_le hc hn)

end Papers.arxiv_2608_05190
