module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Lesmana, Theodore Tjugiarto, "Making
   Every Number from 1 to N Under a Fixed Cycle of $+$, $\times$, $-$, $\div$", arXiv:2610.10095,
   https://arxiv.org/abs/2610.10095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval

/-!
# Rules, Cycles, and Lower Bound for AMSD Number Sequences

Defines the 4-periodic AMSD arithmetic game (`amsd_v2_revised.tex`,
`arXiv:2610.10095v2`, Sections 2–3) under standard Lean axioms, together with basic invariants,
the optimal lower bound, and tightness lemmas for perfect sequences.

## Main declarations

- `Papers.arxiv_2610_10095.Op`: the four arithmetic operations (`add`, `mul`, `sub`, `div`).
- `Papers.arxiv_2610_10095.Op.cycle`, `Op.amsd`, `Op.extPhase`, `Op.dmas`: 4-periodic schedules.
- `Papers.arxiv_2610_10095.Op.apply?`: partial operation semantics with exact positive quotients.
- `Papers.arxiv_2610_10095.stepMove`, `runMoves`, `ReachesFrom`: transitions over `Finset ℤ`.
- `Papers.arxiv_2610_10095.IsPerfectCycle`, `IsPerfect`, `isPerfectCycle_iff_of_pos`: perfect
  sequences reaching `{1, ..., N}` in `N - 1` moves.
- `Papers.arxiv_2610_10095.lower_bound`, `lower_bound_amsd`, `lower_bound_of_not_mem`: every
  valid sequence needs at least `N - 1` moves (and `N` moves when `s ∉ {1, ..., N}`).
- `Papers.arxiv_2610_10095.runMoves_tight_eq`, `runMoves_tight_cons`,
  `isPerfectCycle_final_eq`, `isPerfectCycle_iff_eq_Icc`: tightness and exactness of perfect
  sequences.

## Source correspondence

-  (Section 2): `Op`, `Op.cycle`, `Op.amsd_one_based`, `Op.apply?`,
  `stepMove`, `runMoves`.
-  &  (Section 3): `IsPerfect`, `isPerfectCycle_iff_of_pos`,
  `lower_bound`, `lower_bound_amsd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_10095

/-- Arithmetic operations permitted in a move cycle. -/
inductive Op : Type
  | add
  | mul
  | sub
  | div
  deriving DecidableEq, Repr

/-- Operation prescribed at 0-indexed move `step` for a 4-periodic schedule with phase `shift`. -/
def Op.cycle (shift step : ℕ) : Op :=
  match (shift + step) % 4 with
  | 0 => .add
  | 1 => .mul
  | 2 => .sub
  | _ => .div

/-- The AMSD cycle (`+`, `×`, `-`, `÷`). -/
def Op.amsd (step : ℕ) : Op := Op.cycle 0 step

/-- The extension-phase cycle (`×`, `-`, `÷`, `+`) starting after `4q + 1` AMSD moves. -/
def Op.extPhase (step : ℕ) : Op := Op.cycle 1 step

/-- The DMAS cycle (`÷`, `+`, `×`, `-`) starting with division. -/
def Op.dmas (step : ℕ) : Op := Op.cycle 3 step

theorem Op.cycle_def (shift step : ℕ) :
    Op.cycle shift step =
      match (shift + step) % 4 with
      | 0 => .add
      | 1 => .mul
      | 2 => .sub
      | _ => .div := rfl

@[simp]
theorem Op.amsd_eq (step : ℕ) : Op.amsd step = Op.cycle 0 step := rfl

@[simp]
theorem Op.extPhase_eq (step : ℕ) : Op.extPhase step = Op.cycle 1 step := rfl

@[simp]
theorem Op.dmas_eq (step : ℕ) : Op.dmas step = Op.cycle 3 step := rfl

theorem Op.cycle_mod_four {shift₁ shift₂ step : ℕ} (h : shift₁ % 4 = shift₂ % 4) :
    Op.cycle shift₁ step = Op.cycle shift₂ step := by
  simp only [Op.cycle_def]
  have hmod : (shift₁ + step) % 4 = (shift₂ + step) % 4 := by
    rw [Nat.add_mod, h, ← Nat.add_mod]
  rw [hmod]

@[simp]
theorem Op.cycle_add_four (shift step : ℕ) :
    Op.cycle shift (step + 4) = Op.cycle shift step := by
  simp only [Op.cycle_def]
  have hmod : (shift + (step + 4)) % 4 = (shift + step) % 4 := by omega
  rw [hmod]

@[simp]
theorem Op.cycle_add_left_four (shift step : ℕ) :
    Op.cycle (shift + 4) step = Op.cycle shift step :=
  Op.cycle_mod_four (by omega)

theorem Op.cycle_add (shift a b : ℕ) :
    Op.cycle shift (a + b) = Op.cycle (shift + a) b := by
  simp only [Op.cycle_def, Nat.add_assoc]

theorem Op.cycle_eq_add_of_mod {shift step : ℕ} (h : (shift + step) % 4 = 0) :
    Op.cycle shift step = .add := by
  simp [Op.cycle_def, h]

theorem Op.cycle_eq_mul_of_mod {shift step : ℕ} (h : (shift + step) % 4 = 1) :
    Op.cycle shift step = .mul := by
  simp [Op.cycle_def, h]

theorem Op.cycle_eq_sub_of_mod {shift step : ℕ} (h : (shift + step) % 4 = 2) :
    Op.cycle shift step = .sub := by
  simp [Op.cycle_def, h]

theorem Op.cycle_eq_div_of_mod {shift step : ℕ} (h : (shift + step) % 4 = 3) :
    Op.cycle shift step = .div := by
  simp [Op.cycle_def, h]

theorem Op.cycle_eq_div_iff {shift step : ℕ} :
    Op.cycle shift step = .div ↔ (shift + step) % 4 = 3 := by
  rw [Op.cycle_def]
  have hlt : (shift + step) % 4 < 4 := Nat.mod_lt _ (by omega)
  rcases hq : (shift + step) % 4 with _ | _ | _ | _ | n <;> simp; omega

theorem Op.cycle_eq_mul_iff {shift step : ℕ} :
    Op.cycle shift step = .mul ↔ (shift + step) % 4 = 1 := by
  rw [Op.cycle_def]
  have hlt : (shift + step) % 4 < 4 := Nat.mod_lt _ (by omega)
  rcases hq : (shift + step) % 4 with _ | _ | _ | _ | n <;> simp

/-- 1-indexed characterization of the AMSD cycle (`+`, `×`, `-`, `÷` on residues
`1, 2, 3, 0 mod 4`). -/
theorem Op.amsd_one_based {m : ℕ} (hm : 1 ≤ m) :
    (m % 4 = 1 → Op.amsd (m - 1) = .add) ∧
    (m % 4 = 2 → Op.amsd (m - 1) = .mul) ∧
    (m % 4 = 3 → Op.amsd (m - 1) = .sub) ∧
    (m % 4 = 0 → Op.amsd (m - 1) = .div) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hr
  · exact Op.cycle_eq_add_of_mod (by omega)
  · exact Op.cycle_eq_mul_of_mod (by omega)
  · exact Op.cycle_eq_sub_of_mod (by omega)
  · exact Op.cycle_eq_div_of_mod (by omega)

/-- Operations within a 4-move extension round starting at `step ≡ 0 (mod 4)`. -/
theorem Op.cycle_extPhase_round {step : ℕ} (h : step % 4 = 0) :
    Op.cycle 1 step = .mul ∧ Op.cycle 1 (step + 1) = .sub ∧
      Op.cycle 1 (step + 2) = .div ∧ Op.cycle 1 (step + 3) = .add :=
  ⟨Op.cycle_eq_mul_of_mod (by omega), Op.cycle_eq_sub_of_mod (by omega),
    Op.cycle_eq_div_of_mod (by omega), Op.cycle_eq_add_of_mod (by omega)⟩

/-- Applies `op` to operands `(a, b)`; division requires exact divisibility and positive
quotient. -/
def Op.apply? (op : Op) (a b : ℤ) : Option ℤ :=
  match op with
  | .add => some (a + b)
  | .mul => some (a * b)
  | .sub => some (a - b)
  | .div => if b ≠ 0 ∧ a % b = 0 ∧ 0 < a / b then some (a / b) else none

@[simp]
theorem Op.apply?_add (a b : ℤ) : Op.apply? .add a b = some (a + b) := rfl

@[simp]
theorem Op.apply?_mul (a b : ℤ) : Op.apply? .mul a b = some (a * b) := rfl

@[simp]
theorem Op.apply?_sub (a b : ℤ) : Op.apply? .sub a b = some (a - b) := rfl

theorem Op.apply?_div_eq_some {a b q : ℤ} :
    Op.apply? .div a b = some q ↔ b ≠ 0 ∧ b ∣ a ∧ 0 < q ∧ a = b * q := by
  simp only [Op.apply?]
  split_ifs with h
  · rcases h with ⟨hb, hmod, hpos⟩
    have hdvd : b ∣ a := Int.dvd_iff_emod_eq_zero.mpr hmod
    constructor
    · intro heq
      cases heq
      exact ⟨hb, hdvd, hpos, (Int.mul_ediv_cancel' hdvd).symm⟩
    · intro ⟨_, _, _, heq⟩
      have hdiv : a / b = q := by
        rw [heq, Int.mul_ediv_cancel_left q hb]
      exact congrArg some hdiv
  · constructor
    · intro heq; cases heq
    · rintro ⟨hb, hdvd, hpos, heq⟩
      exfalso
      apply h
      refine ⟨hb, Int.dvd_iff_emod_eq_zero.mp hdvd, ?_⟩
      rwa [heq, Int.mul_ediv_cancel_left q hb]

theorem Op.apply?_div_pos {a b q : ℤ} (h : Op.apply? .div a b = some q) : 0 < q :=
  (Op.apply?_div_eq_some.mp h).2.2.1

theorem Op.apply?_div_exact {a b q : ℤ} (hb : b ≠ 0) (hq : 0 < q) (heq : a = b * q) :
    Op.apply? .div a b = some q :=
  Op.apply?_div_eq_some.mpr ⟨hb, ⟨q, heq⟩, hq, heq⟩

theorem Op.apply?_div_le_self_or_half {a b q : ℤ} (h : Op.apply? .div a b = some q)
    (hb : 1 ≤ b) : (b = 1 ∧ q = a) ∨ (2 ≤ b ∧ 2 * q ≤ a) := by
  obtain ⟨_, _, hpos, heq⟩ := Op.apply?_div_eq_some.mp h
  by_cases hb1 : b = 1
  · left
    exact ⟨hb1, by subst hb1; omega⟩
  · right
    have hb2 : 2 ≤ b := by omega
    refine ⟨hb2, ?_⟩
    have hmul : 2 * q ≤ b * q := Int.mul_le_mul_of_nonneg_right hb2 (by omega)
    omega

theorem Op.apply?_mul_composite {a b q : ℤ} (s : Finset ℤ) (ha : a ∈ s) (hb : b ∈ s)
    (hpos : ∀ x ∈ s, 1 ≤ x) (hnew : q ∉ s) (hmul : Op.apply? .mul a b = some q) :
    ∃ u v : ℤ, 2 ≤ u ∧ 2 ≤ v ∧ u * v = q := by
  simp only [Op.apply?_mul, Option.some.injEq] at hmul
  have ha1 : 1 ≤ a := hpos a ha
  have hb1 : 1 ≤ b := hpos b hb
  by_cases ha_eq : a = 1
  · exfalso; apply hnew; rw [← hmul, ha_eq, one_mul]; exact hb
  · by_cases hb_eq : b = 1
    · exfalso; apply hnew; rw [← hmul, hb_eq, mul_one]; exact ha
    · exact ⟨a, b, by omega, by omega, hmul⟩

/-- Executes one legal move `m = (a, b)` using operation `op` from available set `s`. -/
def stepMove (op : Op) (s : Finset ℤ) (m : ℤ × ℤ) : Option (Finset ℤ) :=
  if m.1 ∈ s ∧ m.2 ∈ s then
    match op.apply? m.1 m.2 with
    | some c => some (insert c s)
    | none => none
  else none

theorem stepMove_def (op : Op) (s : Finset ℤ) (m : ℤ × ℤ) :
    stepMove op s m =
      if m.1 ∈ s ∧ m.2 ∈ s then
        match op.apply? m.1 m.2 with
        | some c => some (insert c s)
        | none => none
      else none := rfl

theorem stepMove_eq_some_iff {op : Op} {s s' : Finset ℤ} {m : ℤ × ℤ} :
    stepMove op s m = some s' ↔
      m.1 ∈ s ∧ m.2 ∈ s ∧ ∃ c, op.apply? m.1 m.2 = some c ∧ s' = insert c s := by
  rw [stepMove_def]
  split_ifs with hm
  · cases hop : op.apply? m.1 m.2 with
    | none => simp
    | some c =>
      simp only [Option.some.injEq, hm, true_and]
      constructor
      · intro h; exact ⟨c, rfl, h.symm⟩
      · rintro ⟨c', hc', rfl⟩; cases hc'; rfl
  · constructor
    · intro h; cases h
    · rintro ⟨hm1, hm2, _⟩; exact False.elim (hm ⟨hm1, hm2⟩)

theorem stepMove_eq_some_of_apply {op : Op} {s : Finset ℤ} {a b c : ℤ}
    (ha : a ∈ s) (hb : b ∈ s) (hc : op.apply? a b = some c) :
    stepMove op s (a, b) = some (insert c s) :=
  stepMove_eq_some_iff.mpr ⟨ha, hb, c, hc, rfl⟩

theorem stepMove_add_of_mem {s : Finset ℤ} {a b : ℤ} (ha : a ∈ s) (hb : b ∈ s) :
    stepMove .add s (a, b) = some (insert (a + b) s) :=
  stepMove_eq_some_of_apply ha hb (Op.apply?_add a b)

theorem stepMove_mul_of_mem {s : Finset ℤ} {a b : ℤ} (ha : a ∈ s) (hb : b ∈ s) :
    stepMove .mul s (a, b) = some (insert (a * b) s) :=
  stepMove_eq_some_of_apply ha hb (Op.apply?_mul a b)

theorem stepMove_sub_of_mem {s : Finset ℤ} {a b : ℤ} (ha : a ∈ s) (hb : b ∈ s) :
    stepMove .sub s (a, b) = some (insert (a - b) s) :=
  stepMove_eq_some_of_apply ha hb (Op.apply?_sub a b)

theorem stepMove_div_exact_of_mem {s : Finset ℤ} {a b q : ℤ}
    (ha : a ∈ s) (hb : b ∈ s) (hb0 : b ≠ 0) (hq : 0 < q) (heq : a = b * q) :
    stepMove .div s (a, b) = some (insert q s) :=
  stepMove_eq_some_of_apply ha hb (Op.apply?_div_exact hb0 hq heq)

theorem stepMove_mono {op : Op} {s s' : Finset ℤ} {m : ℤ × ℤ}
    (h : stepMove op s m = some s') : s ⊆ s' := by
  obtain ⟨_, _, c, _, rfl⟩ := stepMove_eq_some_iff.mp h
  exact Finset.subset_insert c s

theorem stepMove_card_le {op : Op} {s s' : Finset ℤ} {m : ℤ × ℤ}
    (h : stepMove op s m = some s') : s'.card ≤ s.card + 1 := by
  obtain ⟨_, _, c, _, rfl⟩ := stepMove_eq_some_iff.mp h
  exact Finset.card_insert_le c s

/-- Runs a list of moves starting at phase `shift` and 0-based move counter `step`. -/
def runMoves (shift step : ℕ) (s : Finset ℤ) : List (ℤ × ℤ) → Option (Finset ℤ)
  | [] => some s
  | m :: ms =>
      match stepMove (Op.cycle shift step) s m with
      | some s' => runMoves shift (step + 1) s' ms
      | none => none

@[simp]
theorem runMoves_nil (shift step : ℕ) (s : Finset ℤ) :
    runMoves shift step s [] = some s := rfl

@[simp]
theorem runMoves_cons (shift step : ℕ) (s : Finset ℤ) (m : ℤ × ℤ) (ms : List (ℤ × ℤ)) :
    runMoves shift step s (m :: ms) =
      (stepMove (Op.cycle shift step) s m).bind (fun s' => runMoves shift (step + 1) s' ms) := by
  change (match stepMove (Op.cycle shift step) s m with
    | some s' => runMoves shift (step + 1) s' ms
    | none => none) = _
  cases stepMove (Op.cycle shift step) s m <;> rfl

theorem runMoves_cons_of_step {shift step : ℕ} {s s' : Finset ℤ} {m : ℤ × ℤ}
    {ms : List (ℤ × ℤ)} (h : stepMove (Op.cycle shift step) s m = some s') :
    runMoves shift step s (m :: ms) = runMoves shift (step + 1) s' ms := by
  simp [h]

theorem runMoves_cons_eq_some {shift step : ℕ} {s final : Finset ℤ} {m : ℤ × ℤ}
    {ms : List (ℤ × ℤ)} :
    runMoves shift step s (m :: ms) = some final ↔
      ∃ s', stepMove (Op.cycle shift step) s m = some s' ∧
        runMoves shift (step + 1) s' ms = some final := by
  simp [Option.bind_eq_some_iff]

@[simp]
theorem runMoves_append (shift step : ℕ) (s : Finset ℤ) (ms₁ ms₂ : List (ℤ × ℤ)) :
    runMoves shift step s (ms₁ ++ ms₂) =
      (runMoves shift step s ms₁).bind
        (fun s' => runMoves shift (step + ms₁.length) s' ms₂) := by
  induction ms₁ generalizing step s with
  | nil => simp
  | cons m ms₁ ih =>
    simp only [List.cons_append, runMoves_cons, List.length_cons]
    cases stepMove (Op.cycle shift step) s m with
    | none => rfl
    | some s' =>
      simpa only [Option.bind_some, Nat.add_assoc, Nat.add_comm 1 ms₁.length] using
        ih (step + 1) s'

theorem runMoves_append_eq_some {shift step : ℕ} {s final : Finset ℤ}
    {ms₁ ms₂ : List (ℤ × ℤ)} :
    runMoves shift step s (ms₁ ++ ms₂) = some final ↔
      ∃ mid, runMoves shift step s ms₁ = some mid ∧
        runMoves shift (step + ms₁.length) mid ms₂ = some final := by
  simp [Option.bind_eq_some_iff]

theorem runMoves_shift_add (shift a step : ℕ) (s : Finset ℤ) (ms : List (ℤ × ℤ)) :
    runMoves (shift + a) step s ms = runMoves shift (step + a) s ms := by
  induction ms generalizing step s with
  | nil => rfl
  | cons m ms ih =>
    have hop : Op.cycle (shift + a) step = Op.cycle shift (step + a) := by
      rw [← Op.cycle_add, Nat.add_comm step a, Op.cycle_add]
    simp only [runMoves_cons, hop]
    cases stepMove (Op.cycle shift (step + a)) s m with
    | none => rfl
    | some s' =>
      simpa only [Option.bind_some, Nat.add_right_comm] using ih (step + 1) s'

theorem runMoves_shift_mod4 {shift₁ shift₂ : ℕ} (h : shift₁ % 4 = shift₂ % 4)
    (step : ℕ) (s : Finset ℤ) (ms : List (ℤ × ℤ)) :
    runMoves shift₁ step s ms = runMoves shift₂ step s ms := by
  induction ms generalizing step s with
  | nil => rfl
  | cons m ms ih =>
    simp only [runMoves_cons, Op.cycle_mod_four h]
    cases stepMove (Op.cycle shift₂ step) s m with
    | none => rfl
    | some s' => exact ih (step + 1) s'

theorem runMoves_mono {shift step : ℕ} {s final : Finset ℤ} {ms : List (ℤ × ℤ)}
    (h : runMoves shift step s ms = some final) : s ⊆ final := by
  induction ms generalizing step s with
  | nil => cases h; exact Finset.Subset.rfl
  | cons m ms ih =>
    obtain ⟨s', hs', htail⟩ := runMoves_cons_eq_some.mp h
    exact (stepMove_mono hs').trans (ih htail)

theorem runMoves_card_le {shift step : ℕ} {s final : Finset ℤ} {ms : List (ℤ × ℤ)}
    (h : runMoves shift step s ms = some final) : final.card ≤ s.card + ms.length := by
  induction ms generalizing step s with
  | nil => cases h; simp
  | cons m ms ih =>
    obtain ⟨s', hs', htail⟩ := runMoves_cons_eq_some.mp h
    have h1 : s'.card ≤ s.card + 1 := stepMove_card_le hs'
    have h2 : final.card ≤ s'.card + ms.length := ih htail
    simp only [List.length_cons]
    omega

/-- `ReachesFrom shift step init moves target` holds if running `moves` from `init` at
`(shift, step)` succeeds and constructs every integer in `target`. -/
def ReachesFrom (shift step : ℕ) (init : Finset ℤ) (moves : List (ℤ × ℤ))
    (target : Finset ℤ) : Prop :=
  ∃ final, runMoves shift step init moves = some final ∧ target ⊆ final

theorem reachesFrom_iff {shift step : ℕ} {init : Finset ℤ} {moves : List (ℤ × ℤ)}
    {target : Finset ℤ} :
    ReachesFrom shift step init moves target ↔
      ∃ final, runMoves shift step init moves = some final ∧ target ⊆ final := Iff.rfl

theorem reachesFrom_of_runMoves {shift step : ℕ} {init final target : Finset ℤ}
    {moves : List (ℤ × ℤ)} (hrun : runMoves shift step init moves = some final)
    (hsub : target ⊆ final) : ReachesFrom shift step init moves target :=
  ⟨final, hrun, hsub⟩

/-- A sequence of moves is `shift`-perfect for `N` starting from `s` if `s ∈ {1, ..., N}`, it
uses `N - 1` moves, and it constructs all of `{1, ..., N}` under `Op.cycle shift`. -/
def IsPerfectCycle (shift : ℕ) (s : ℤ) (N : ℕ) (moves : List (ℤ × ℤ)) : Prop :=
  1 ≤ s ∧ s ≤ N ∧ moves.length = N - 1 ∧ ReachesFrom shift 0 {s} moves (Finset.Icc 1 (N : ℤ))

/-- A sequence is perfect under AMSD starting from `s` when `IsPerfectCycle 0 s N moves`. -/
def IsPerfect (s : ℤ) (N : ℕ) (moves : List (ℤ × ℤ)) : Prop :=
  IsPerfectCycle 0 s N moves

@[simp]
theorem isPerfect_eq (s : ℤ) (N : ℕ) (moves : List (ℤ × ℤ)) :
    IsPerfect s N moves = IsPerfectCycle 0 s N moves := rfl

theorem isPerfectCycle_iff {shift : ℕ} {s : ℤ} {N : ℕ} {moves : List (ℤ × ℤ)} :
    IsPerfectCycle shift s N moves ↔
      1 ≤ s ∧ s ≤ N ∧ moves.length = N - 1 ∧
        ReachesFrom shift 0 {s} moves (Finset.Icc 1 (N : ℤ)) := Iff.rfl

/-- Lower bound: starting from any `s : ℤ`, reaching all of `{1, ..., N}` under `Op.cycle shift`
requires at least `N - 1` moves (in particular when `s ∈ {1, ..., N}`). -/
theorem lower_bound (shift : ℕ) (s : ℤ) (N : ℕ)
    (moves : List (ℤ × ℤ)) (final : Finset ℤ)
    (hrun : runMoves shift 0 {s} moves = some final)
    (hcov : Finset.Icc (1 : ℤ) N ⊆ final) :
    N - 1 ≤ moves.length := by
  have hcard_icc : (Finset.Icc (1 : ℤ) N).card = N := by
    rw [Int.card_Icc]
    omega
  have hle1 : N ≤ final.card := by
    rw [← hcard_icc]
    exact Finset.card_le_card hcov
  have hle2 : final.card ≤ ({s} : Finset ℤ).card + moves.length :=
    runMoves_card_le hrun
  simp only [Finset.card_singleton] at hle2
  omega

/-- Lower bound specialized to the AMSD cycle (`shift = 0`). -/
theorem lower_bound_amsd (s : ℤ) (N : ℕ)
    (moves : List (ℤ × ℤ)) (final : Finset ℤ)
    (hrun : runMoves 0 0 {s} moves = some final)
    (hcov : Finset.Icc (1 : ℤ) N ⊆ final) :
    N - 1 ≤ moves.length :=
  lower_bound 0 s N moves final hrun hcov

/-- Stronger lower bound when `s ∉ {1, ..., N}`: reaching all of `{1, ..., N}` requires at least
`N` moves. -/
theorem lower_bound_of_not_mem (shift : ℕ) {s : ℤ} {N : ℕ}
    (hnot : s ∉ Finset.Icc (1 : ℤ) N) (moves : List (ℤ × ℤ)) (final : Finset ℤ)
    (hrun : runMoves shift 0 {s} moves = some final)
    (hcov : Finset.Icc (1 : ℤ) N ⊆ final) :
    N ≤ moves.length := by
  have hs_fin : s ∈ final := runMoves_mono hrun (Finset.mem_singleton_self s)
  have hsub : insert s (Finset.Icc (1 : ℤ) N) ⊆ final := Finset.insert_subset hs_fin hcov
  have hcard_icc : (Finset.Icc (1 : ℤ) N).card = N := by
    rw [Int.card_Icc]
    omega
  have hle1 : N + 1 ≤ final.card := by
    rw [← hcard_icc, ← Finset.card_insert_of_notMem hnot]
    exact Finset.card_le_card hsub
  have hle2 : final.card ≤ ({s} : Finset ℤ).card + moves.length := runMoves_card_le hrun
  simp only [Finset.card_singleton] at hle2
  omega

/-- General tightness invariant: if `s.card + ms.length = target.card` and running `ms` covers
`target`, then `ms` finishes at `target`. -/
theorem runMoves_tight_eq {shift step : ℕ} {s target final : Finset ℤ}
    {ms : List (ℤ × ℤ)} (hlen : s.card + ms.length = target.card)
    (hrun : runMoves shift step s ms = some final) (hcov : target ⊆ final) :
    final = target := by
  have hle : final.card ≤ target.card := by
    calc
      final.card ≤ s.card + ms.length := runMoves_card_le hrun
      _ = target.card := hlen
  exact (Finset.eq_of_subset_of_card_le hcov hle).symm

theorem runMoves_tight_cons {shift step : ℕ} {s target final : Finset ℤ}
    {m : ℤ × ℤ} {ms : List (ℤ × ℤ)}
    (hsub : s ⊆ target) (hlen : s.card + (m :: ms).length = target.card)
    (hrun : runMoves shift step s (m :: ms) = some final) (hcov : target ⊆ final) :
    ∃ c s', (Op.cycle shift step).apply? m.1 m.2 = some c ∧
      m.1 ∈ s ∧ m.2 ∈ s ∧ c ∉ s ∧ c ∈ target ∧ s' = insert c s ∧ s' ⊆ target ∧
      s'.card + ms.length = target.card ∧ runMoves shift (step + 1) s' ms = some final := by
  have hfinal : final = target := runMoves_tight_eq hlen hrun hcov
  obtain ⟨s', hs', htail⟩ := runMoves_cons_eq_some.mp hrun
  obtain ⟨hm1, hm2, c, hc, rfl⟩ := stepMove_eq_some_iff.mp hs'
  have hcard_tail : target.card ≤ (insert c s).card + ms.length := by
    rw [← hfinal]
    exact runMoves_card_le htail
  simp only [List.length_cons] at hlen
  have hc_not : c ∉ s := by
    intro hmem
    rw [Finset.insert_eq_of_mem hmem] at hcard_tail
    omega
  have hs'_card : (insert c s).card = s.card + 1 := Finset.card_insert_of_notMem hc_not
  have hc_target : c ∈ target := by
    rw [← hfinal]
    exact runMoves_mono htail (Finset.mem_insert_self c s)
  have hs'_sub : insert c s ⊆ target := Finset.insert_subset hc_target hsub
  exact ⟨c, insert c s, hc, hm1, hm2, hc_not, hc_target, rfl, hs'_sub, by omega, htail⟩

theorem isPerfectCycle_final_eq {shift : ℕ} {s : ℤ} {N : ℕ} {moves : List (ℤ × ℤ)}
    (h : IsPerfectCycle shift s N moves) :
    runMoves shift 0 {s} moves = some (Finset.Icc (1 : ℤ) N) := by
  obtain ⟨_, _, hlen, final, hrun, hcov⟩ := h
  have hcard : ({s} : Finset ℤ).card + moves.length = (Finset.Icc (1 : ℤ) N).card := by
    rw [Finset.card_singleton, Int.card_Icc, hlen]
    omega
  have hfinal : final = Finset.Icc (1 : ℤ) N :=
    runMoves_tight_eq hcard hrun hcov
  rwa [hfinal] at hrun

theorem isPerfectCycle_iff_eq_Icc {shift : ℕ} {s : ℤ} {N : ℕ} {moves : List (ℤ × ℤ)} :
    IsPerfectCycle shift s N moves ↔
      1 ≤ s ∧ s ≤ N ∧ moves.length = N - 1 ∧
        runMoves shift 0 {s} moves = some (Finset.Icc (1 : ℤ) N) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, isPerfectCycle_final_eq h⟩
  · rintro ⟨hs1, hsN, hlen, hrun⟩
    exact ⟨hs1, hsN, hlen, Finset.Icc 1 (N : ℤ), hrun, Finset.Subset.rfl⟩

/-- For any `N ≥ 1`, `s ∈ {1, ..., N}` is automatic whenever `N - 1` moves reach `{1, ..., N}`
from `{s}`, so `IsPerfectCycle` is equivalent to `moves.length = N - 1` and `ReachesFrom`. -/
theorem isPerfectCycle_iff_of_pos {shift : ℕ} {s : ℤ} {N : ℕ} (hN : 1 ≤ N)
    {moves : List (ℤ × ℤ)} :
    IsPerfectCycle shift s N moves ↔
      moves.length = N - 1 ∧ ReachesFrom shift 0 {s} moves (Finset.Icc 1 (N : ℤ)) := by
  constructor
  · intro h
    exact ⟨h.2.2.1, h.2.2.2⟩
  · rintro ⟨hlen, final, hrun, hcov⟩
    by_contra hnot_perfect
    have hs_not : s ∉ Finset.Icc (1 : ℤ) N := by
      intro hs_mem
      rcases Finset.mem_Icc.mp hs_mem with ⟨hs1, hsN⟩
      exact hnot_perfect ⟨hs1, hsN, hlen, final, hrun, hcov⟩
    have hge := lower_bound_of_not_mem shift hs_not moves final hrun hcov
    omega

end Papers.arxiv_2610_10095

end
