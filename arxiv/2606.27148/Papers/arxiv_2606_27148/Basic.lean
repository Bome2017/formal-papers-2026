module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micah Dykhuis, Lauren Keough, Sydney
   Lipton, "Hypercups: Flipping Cups With More Than Two Sides", arXiv:2606.27148,
   https://arxiv.org/abs/2606.27148v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic

/-!
# Hypercup Configurations, Moves, and Foundational Conditions

Foundational definitions and structural lemmas for the $(n, m, k)$ hypercup rotation problem from
Micah Dykhuis, Lauren Keough, and Sydney Lipton, *Hypercups: Flipping Cups With More Than Two
Sides* (`arXiv:2606.27148v1`).

A $k$-hypercup has states in `ZMod k` (with canonical representatives $0, 1, \dots, k - 1$ when
$1 \le k$), and rotating a hypercup increments its state by $1$ modulo $k$. Starting from $n$
hypercups in state $0$, each move rotates a subset of $m$ hypercups, aiming to reach the target
configuration in which every hypercup has state $k - 1$ (equivalently, the sum of all state values
equals $n(k - 1)$).

## Main declarations

- **Hypercup states and rotations**: `Hypercup.rotateCup`, `Hypercup.rotateCup_iterate`,
  `Hypercup.val_rotateCup_of_lt`, `Hypercup.val_rotateCup_eq_zero_iff`,
  `Hypercup.val_rotateCup_of_ne`, `Hypercup.val_rotateCup_ite`, `Hypercup.targetState`,
  `Hypercup.targetConfig`, `Hypercup.val_targetState`, `Hypercup.rotateCup_targetState`.
- **Moves and cup rotation counts**: `Hypercup.applyMove`, `Hypercup.applyMoves`,
  `Hypercup.cupRotations`, `Hypercup.applyMoves_eq_add_cupRotations`,
  `Hypercup.applyMoves_zero_apply`, `Hypercup.cupRotations_le_length`,
  `Hypercup.IsValidMoveSeq`, `Hypercup.sum_cupRotations_eq_sum_map_card`,
  `Hypercup.sum_cupRotations`.
- **State sum and solvability**: `Hypercup.stateSum`, `Hypercup.stateSum_targetConfig`,
  `Hypercup.stateSum_le_mul_pred`, `Hypercup.IsSolved`, `Hypercup.isSolved_iff_forall_val_eq`,
  `Hypercup.isSolved_iff_eq_targetConfig`, `Hypercup.Solves`, `Hypercup.solves_iff_isSolved`,
  `Hypercup.solves_iff_forall_cupRotations_mod`, `Hypercup.SolvesIn`, `Hypercup.solvesIn_iff_fin`,
  `Hypercup.IsSolvable`, `Hypercup.isSolvable_iff_exists_solvesIn`.
- **Divisibility, reset, and rational ceiling bounds**: `Hypercup.DivisibilityCondition`,
  `Hypercup.ResetCondition`, `Hypercup.nat_ceil_div_zero_left`, `Hypercup.nat_ceil_div_le_iff`,
  `Hypercup.lt_nat_ceil_div_iff`, `Hypercup.nat_ceil_div_eq`, `Hypercup.nat_ceil_div_pos`,
  `Hypercup.le_nat_ceil_div_mul`, `Hypercup.nat_ceil_div_sub_one_mul_lt`,
  `Hypercup.divisibility_and_reset_12_5_2_4`, `Hypercup.divisibility_and_not_reset_8_6_2_2`.
- **Introductory three-cup trick**: `Hypercup.winningCombo3`, `Hypercup.losingCombo3`,
  `Hypercup.trickMoves3`, `Hypercup.applyMoves_winningCombo3_singleton`,
  `Hypercup.applyMoves_winningCombo3_trickMoves3`, `Hypercup.rightSideUpCount`,
  `Hypercup.rightSideUpCount_applyMove_sub`, `Hypercup.even_rightSideUpCount_applyMoves_iff`,
  `Hypercup.applyMoves_losingCombo3_ne_zero`.
- **Equal-block construction when $m \mid n$**: `Hypercup.blockMove`, `Hypercup.card_blockMove`,
  `Hypercup.groupSplitMoves`, `Hypercup.length_groupSplitMoves`,
  `Hypercup.solves_groupSplitMoves`, `Hypercup.solvesIn_div_of_dvd`,
  `Hypercup.mul_pred_le_length_mul_of_solves`, `Hypercup.div_le_length_of_solves`.

## Source correspondence

- `\label{fig:winningcombo}`, `\label{fig:losingcombo}` (introductory 3-cup trick and parity
  invariant): `Hypercup.winningCombo3`, `Hypercup.losingCombo3`, `Hypercup.trickMoves3`,
  `Hypercup.rightSideUpCount`, `Hypercup.rightSideUpCount_applyMove_sub`,
  `Hypercup.applyMoves_losingCombo3_ne_zero`.
- `\label{def:hypercup}` ($k$-hypercup states and rotation modulo $k$): `Hypercup.rotateCup`,
  `Hypercup.targetState`, `Hypercup.rotateCup_targetState`, `Hypercup.val_rotateCup_eq_zero_iff`,
  `Hypercup.val_rotateCup_of_ne`.
- `\label{def:solved}` (solved state sum $s = n(k - 1)$ and solvability of the $(n, m, k)$
  problem): `Hypercup.stateSum`, `Hypercup.IsSolved`, `Hypercup.isSolved_iff_eq_targetConfig`,
  `Hypercup.Solves`, `Hypercup.SolvesIn`, `Hypercup.IsSolvable`.
- `\label{thm:numberofmoves}` (Divisibility and Reset Conditions):
  `Hypercup.DivisibilityCondition`, `Hypercup.ResetCondition`.
- Group-splitting construction for $m \mid n$: `Hypercup.blockMove`, `Hypercup.groupSplitMoves`,
  `Hypercup.solves_groupSplitMoves`, `Hypercup.solvesIn_div_of_dvd`,
  `Hypercup.div_le_length_of_solves`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Hypercup

/-! ### Hypercup states and single-cup rotation -/

/-- Rotate a $k$-hypercup once, increasing its state in `ZMod k` by $1$. -/
def rotateCup {k : ℕ} (s : ZMod k) : ZMod k :=
  s + 1

/-- Definitional unfolding of `rotateCup`. -/
theorem rotateCup_def {k : ℕ} (s : ZMod k) : rotateCup s = s + 1 :=
  rfl

@[simp, grind =]
theorem rotateCup_zero (k : ℕ) : rotateCup (0 : ZMod k) = 1 := by
  simp [rotateCup]

/-- Rotating a $k$-hypercup $r$ times adds $(r : \mathrm{ZMod}\; k)$ to its state. -/
@[simp, grind =]
theorem rotateCup_iterate {k : ℕ} (r : ℕ) (s : ZMod k) :
    rotateCup^[r] s = s + (r : ZMod k) := by
  induction r generalizing s with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, rotateCup_def, ih]
    push_cast
    ring

/-- If a hypercup's canonical state value satisfies `s.val + 1 < k`, rotating it increases `.val`
by `1`. -/
theorem val_rotateCup_of_lt {k : ℕ} {s : ZMod k} (hs : s.val + 1 < k) :
    (rotateCup s).val = s.val + 1 := by
  have : NeZero k := ⟨by omega⟩
  have hcast : rotateCup s = ((s.val + 1 : ℕ) : ZMod k) := by
    rw [rotateCup_def]
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hs]

/-- The target state $k - 1$ of a $k$-hypercup in `ZMod k`. -/
def targetState (k : ℕ) : ZMod k :=
  ((k - 1 : ℕ) : ZMod k)

/-- Definitional unfolding of `targetState`. -/
theorem targetState_def (k : ℕ) : targetState k = ((k - 1 : ℕ) : ZMod k) :=
  rfl

/-- The target configuration of $n$ $k$-hypercups in which every cup is in `targetState k`. -/
def targetConfig (n k : ℕ) : Fin n → ZMod k :=
  fun _ ↦ targetState k

/-- Definitional unfolding of `targetConfig`. -/
theorem targetConfig_def (n k : ℕ) : targetConfig n k = fun _ ↦ targetState k :=
  rfl

@[simp, grind =]
theorem targetConfig_apply (n k : ℕ) (c : Fin n) : targetConfig n k c = targetState k :=
  rfl

/-- For $1 \le k$, the canonical value of `targetState k` is $k - 1$. -/
theorem val_targetState {k : ℕ} (hk : 1 ≤ k) : (targetState k).val = k - 1 := by
  have : NeZero k := ⟨by omega⟩
  rw [targetState_def, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- Rotating a hypercup in state $k - 1$ resets it to state $0$. -/
theorem rotateCup_targetState {k : ℕ} (hk : 1 ≤ k) : rotateCup (targetState k) = 0 := by
  rw [rotateCup_def, targetState_def]
  have hcast : (((k - 1 : ℕ) : ZMod k) + 1) = ((k - 1 + 1 : ℕ) : ZMod k) := by push_cast; rfl
  rw [hcast, Nat.sub_add_cancel hk, ZMod.natCast_self]

/-- For $1 \le k$, a rotated hypercup has canonical value $0$ if and only if its state before
rotation had canonical value $k - 1$. -/
theorem val_rotateCup_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) (s : ZMod k) :
    (rotateCup s).val = 0 ↔ s.val = k - 1 := by
  have : NeZero k := ⟨by omega⟩
  have hslt : s.val < k := ZMod.val_lt s
  constructor
  · intro h0
    by_contra hne
    have hlt : s.val + 1 < k := by omega
    have hval := val_rotateCup_of_lt hlt
    omega
  · intro heq
    have hs : s = targetState k := by
      apply ZMod.val_injective
      rw [heq, val_targetState hk]
    rw [hs, rotateCup_targetState hk, ZMod.val_zero]

/-- If `s.val = k - 1` with $1 \le k$, rotating `s` resets its canonical state value to `0`. -/
theorem val_rotateCup_eq_zero_of_eq {k : ℕ} (hk : 1 ≤ k) {s : ZMod k} (hs : s.val = k - 1) :
    (rotateCup s).val = 0 :=
  (val_rotateCup_eq_zero_iff hk s).mpr hs

/-- For $1 \le k$, rotating any hypercup not in state $k - 1$ increases its canonical state value
by $1$. -/
theorem val_rotateCup_of_ne {k : ℕ} (hk : 1 ≤ k) {s : ZMod k} (hs : s.val ≠ k - 1) :
    (rotateCup s).val = s.val + 1 := by
  have : NeZero k := ⟨by omega⟩
  have hslt : s.val < k := ZMod.val_lt s
  exact val_rotateCup_of_lt (by omega)

/-- Piecewise formula for the canonical value of `rotateCup s` when $1 \le k$. -/
theorem val_rotateCup_ite {k : ℕ} (hk : 1 ≤ k) (s : ZMod k) :
    (rotateCup s).val = if s.val = k - 1 then 0 else s.val + 1 := by
  split_ifs with hs
  · exact val_rotateCup_eq_zero_of_eq hk hs
  · exact val_rotateCup_of_ne hk hs

/-! ### Moves, move sequences, and cup rotation counts -/

/-- Apply a single move `S : Finset (Fin n)` to configuration `x`, rotating every cup in `S` and
leaving all other cups unchanged. -/
def applyMove {n k : ℕ} (x : Fin n → ZMod k) (S : Finset (Fin n)) : Fin n → ZMod k :=
  fun c ↦ if c ∈ S then rotateCup (x c) else x c

/-- Definitional unfolding of `applyMove`. -/
theorem applyMove_def {n k : ℕ} (x : Fin n → ZMod k) (S : Finset (Fin n)) :
    applyMove x S = fun c ↦ if c ∈ S then rotateCup (x c) else x c :=
  rfl

@[grind =]
theorem applyMove_apply {n k : ℕ} (x : Fin n → ZMod k) (S : Finset (Fin n)) (c : Fin n) :
    applyMove x S c = if c ∈ S then rotateCup (x c) else x c :=
  rfl

@[simp, grind =]
theorem applyMove_of_mem {n k : ℕ} (x : Fin n → ZMod k) {S : Finset (Fin n)} {c : Fin n}
    (hc : c ∈ S) : applyMove x S c = rotateCup (x c) := by
  simp [applyMove, hc]

@[simp, grind =]
theorem applyMove_of_notMem {n k : ℕ} (x : Fin n → ZMod k) {S : Finset (Fin n)} {c : Fin n}
    (hc : c ∉ S) : applyMove x S c = x c := by
  simp [applyMove, hc]

@[simp, grind =]
theorem applyMove_empty {n k : ℕ} (x : Fin n → ZMod k) :
    applyMove x (∅ : Finset (Fin n)) = x := by
  ext c
  simp

/-- Apply a sequence of moves `ms : List (Finset (Fin n))` from left to right starting at `x`. -/
def applyMoves {n k : ℕ} (x : Fin n → ZMod k) (ms : List (Finset (Fin n))) : Fin n → ZMod k :=
  ms.foldl applyMove x

/-- Definitional unfolding of `applyMoves`. -/
theorem applyMoves_def {n k : ℕ} (x : Fin n → ZMod k) (ms : List (Finset (Fin n))) :
    applyMoves x ms = ms.foldl applyMove x :=
  rfl

@[simp, grind =]
theorem applyMoves_nil {n k : ℕ} (x : Fin n → ZMod k) : applyMoves x [] = x :=
  rfl

@[simp, grind =]
theorem applyMoves_cons {n k : ℕ} (x : Fin n → ZMod k) (S : Finset (Fin n))
    (ms : List (Finset (Fin n))) :
    applyMoves x (S :: ms) = applyMoves (applyMove x S) ms :=
  rfl

@[simp, grind =]
theorem applyMoves_append {n k : ℕ} (x : Fin n → ZMod k) (ms₁ ms₂ : List (Finset (Fin n))) :
    applyMoves x (ms₁ ++ ms₂) = applyMoves (applyMoves x ms₁) ms₂ :=
  List.foldl_append

@[grind =]
theorem applyMoves_singleton {n k : ℕ} (x : Fin n → ZMod k) (S : Finset (Fin n)) :
    applyMoves x [S] = applyMove x S :=
  rfl

/-- Number of moves in `ms` that include hypercup `c`. -/
def cupRotations {n : ℕ} (ms : List (Finset (Fin n))) (c : Fin n) : ℕ :=
  ms.countP (fun S ↦ decide (c ∈ S))

/-- Definitional unfolding of `cupRotations`. -/
theorem cupRotations_def {n : ℕ} (ms : List (Finset (Fin n))) (c : Fin n) :
    cupRotations ms c = ms.countP (fun S ↦ decide (c ∈ S)) :=
  rfl

@[simp, grind =]
theorem cupRotations_nil {n : ℕ} (c : Fin n) :
    cupRotations ([] : List (Finset (Fin n))) c = 0 :=
  rfl

@[simp, grind =]
theorem cupRotations_cons {n : ℕ} (S : Finset (Fin n)) (ms : List (Finset (Fin n))) (c : Fin n) :
    cupRotations (S :: ms) c = cupRotations ms c + if c ∈ S then 1 else 0 := by
  simp [cupRotations, List.countP_cons]

@[simp, grind =]
theorem cupRotations_append {n : ℕ} (ms₁ ms₂ : List (Finset (Fin n))) (c : Fin n) :
    cupRotations (ms₁ ++ ms₂) c = cupRotations ms₁ c + cupRotations ms₂ c := by
  simp [cupRotations, List.countP_append]

@[simp, grind =]
theorem cupRotations_replicate {n : ℕ} (r : ℕ) (S : Finset (Fin n)) (c : Fin n) :
    cupRotations (List.replicate r S) c = if c ∈ S then r else 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, cupRotations_cons, ih]
    split_ifs <;> omega

/-- After applying move sequence `ms` to configuration `x`, cup `c` has state
`x c + (cupRotations ms c : ZMod k)`. -/
@[simp]
theorem applyMoves_eq_add_cupRotations {n k : ℕ} (x : Fin n → ZMod k)
    (ms : List (Finset (Fin n))) (c : Fin n) :
    applyMoves x ms c = x c + (cupRotations ms c : ZMod k) := by
  induction ms generalizing x with
  | nil => simp
  | cons S ms ih =>
    rw [applyMoves_cons, ih, cupRotations_cons, applyMove_apply]
    by_cases hc : c ∈ S
    · simp only [hc, ↓reduceIte, rotateCup_def, Nat.cast_add, Nat.cast_one]
      ring
    · simp [hc]

/-- Starting from the all-zero configuration, cup `c` after `ms` has state
`(cupRotations ms c : ZMod k)`. -/
theorem applyMoves_zero_apply {n k : ℕ} (ms : List (Finset (Fin n))) (c : Fin n) :
    applyMoves (0 : Fin n → ZMod k) ms c = (cupRotations ms c : ZMod k) := by
  simp

/-- A hypercup cannot be rotated more times than the total number of moves in `ms`. -/
theorem cupRotations_le_length {n : ℕ} (ms : List (Finset (Fin n))) (c : Fin n) :
    cupRotations ms c ≤ ms.length :=
  List.countP_le_length

/-- A move sequence `ms` is valid for step size `m` when every move rotates exactly `m` cups. -/
def IsValidMoveSeq {n : ℕ} (m : ℕ) (ms : List (Finset (Fin n))) : Prop :=
  ∀ S ∈ ms, S.card = m

/-- Definitional unfolding of `IsValidMoveSeq`. -/
theorem isValidMoveSeq_def {n : ℕ} (m : ℕ) (ms : List (Finset (Fin n))) :
    IsValidMoveSeq m ms ↔ ∀ S ∈ ms, S.card = m :=
  Iff.rfl

/-- Decidability of `IsValidMoveSeq m ms`. -/
instance instDecidableIsValidMoveSeq {n : ℕ} (m : ℕ) (ms : List (Finset (Fin n))) :
    Decidable (IsValidMoveSeq m ms) :=
  inferInstanceAs (Decidable (∀ S ∈ ms, S.card = m))

@[simp]
theorem isValidMoveSeq_nil {n : ℕ} (m : ℕ) :
    IsValidMoveSeq m ([] : List (Finset (Fin n))) := by
  simp [IsValidMoveSeq]

@[simp, grind =]
theorem isValidMoveSeq_cons {n : ℕ} (m : ℕ) (S : Finset (Fin n)) (ms : List (Finset (Fin n))) :
    IsValidMoveSeq m (S :: ms) ↔ S.card = m ∧ IsValidMoveSeq m ms := by
  simp [IsValidMoveSeq]

@[simp, grind =]
theorem isValidMoveSeq_append {n : ℕ} (m : ℕ) (ms₁ ms₂ : List (Finset (Fin n))) :
    IsValidMoveSeq m (ms₁ ++ ms₂) ↔ IsValidMoveSeq m ms₁ ∧ IsValidMoveSeq m ms₂ := by
  simp [IsValidMoveSeq, or_imp, forall_and]

@[simp, grind =]
theorem isValidMoveSeq_replicate {n : ℕ} (m r : ℕ) (S : Finset (Fin n)) :
    IsValidMoveSeq m (List.replicate r S) ↔ r = 0 ∨ S.card = m := by
  cases r with
  | zero => simp [IsValidMoveSeq]
  | succ r => simp [IsValidMoveSeq]

/-- Any nonempty valid move sequence on `n` cups has move size `m ≤ n`. -/
theorem IsValidMoveSeq.le_of_ne_nil {n m : ℕ} {ms : List (Finset (Fin n))}
    (hms : IsValidMoveSeq m ms) (hne : ms ≠ []) : m ≤ n := by
  obtain ⟨S, ms', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hcard : S.card = m := (isValidMoveSeq_cons m S ms').mp hms |>.1
  have hle : S.card ≤ Fintype.card (Fin n) := S.card_le_univ
  simpa [hcard] using hle

/-- Double-counting the cup-move incidences gives the sum of move cardinalities. -/
theorem sum_cupRotations_eq_sum_map_card {n : ℕ} (ms : List (Finset (Fin n))) :
    ∑ c : Fin n, cupRotations ms c = (ms.map Finset.card).sum := by
  induction ms with
  | nil => simp
  | cons S ms ih =>
    simp only [cupRotations_cons, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    have hcard : (∑ c : Fin n, if c ∈ S then 1 else 0) = S.card := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun c : Fin n ↦ c ∈ S) = S := by
        ext c
        simp
      simp [hfilt]
    omega

/-- In any valid `m`-cup move sequence `ms`, the sum of cup rotation counts equals
`ms.length * m`. -/
theorem sum_cupRotations {n m : ℕ} {ms : List (Finset (Fin n))} (hms : IsValidMoveSeq m ms) :
    ∑ c : Fin n, cupRotations ms c = ms.length * m := by
  rw [sum_cupRotations_eq_sum_map_card]
  induction ms with
  | nil => simp
  | cons S ms ih =>
    obtain ⟨hS, hms'⟩ := (isValidMoveSeq_cons m S ms).mp hms
    simp only [List.map_cons, List.sum_cons, hS, ih hms', List.length_cons]
    ring

/-! ### State sum, solved configurations, and solvability -/

/-- Sum of the canonical integer state values `{0, ..., k - 1}` across all `n` hypercups. -/
def stateSum {n k : ℕ} (x : Fin n → ZMod k) : ℕ :=
  ∑ c : Fin n, (x c).val

/-- Definitional unfolding of `stateSum`. -/
theorem stateSum_def {n k : ℕ} (x : Fin n → ZMod k) :
    stateSum x = ∑ c : Fin n, (x c).val :=
  rfl

@[simp, grind =]
theorem stateSum_zero (n k : ℕ) : stateSum (0 : Fin n → ZMod k) = 0 := by
  simp [stateSum]

/-- For $1 \le k$, the target configuration has state sum $n(k - 1)$. -/
theorem stateSum_targetConfig {n k : ℕ} (hk : 1 ≤ k) :
    stateSum (targetConfig n k) = n * (k - 1) := by
  simp [stateSum, val_targetState hk]

/-- For $1 \le k$, every configuration of $n$ $k$-hypercups has state sum at most $n(k - 1)$. -/
theorem stateSum_le_mul_pred {n k : ℕ} (hk : 1 ≤ k) (x : Fin n → ZMod k) :
    stateSum x ≤ n * (k - 1) := by
  have : NeZero k := ⟨by omega⟩
  calc
    stateSum x = ∑ c : Fin n, (x c).val := rfl
    _ ≤ ∑ _c : Fin n, (k - 1) := by
      apply Finset.sum_le_sum
      intro c _
      have hlt : (x c).val < k := ZMod.val_lt (x c)
      omega
    _ = n * (k - 1) := by simp

/-- A configuration `x` of $n$ $k$-hypercups is solved when the sum of the states of all $n$
hypercups equals $n(k - 1)$. -/
def IsSolved {n k : ℕ} (x : Fin n → ZMod k) : Prop :=
  stateSum x = n * (k - 1)

/-- Definitional unfolding of `IsSolved`. -/
theorem isSolved_def {n k : ℕ} (x : Fin n → ZMod k) :
    IsSolved x ↔ stateSum x = n * (k - 1) :=
  Iff.rfl

/-- Decidability of `IsSolved x`. -/
instance instDecidableIsSolved {n k : ℕ} (x : Fin n → ZMod k) : Decidable (IsSolved x) :=
  inferInstanceAs (Decidable (stateSum x = n * (k - 1)))

/-- For $1 \le k$, a configuration has state sum $n(k - 1)$ if and only if every hypercup has
canonical state value $k - 1$. -/
theorem isSolved_iff_forall_val_eq {n k : ℕ} (hk : 1 ≤ k) (x : Fin n → ZMod k) :
    IsSolved x ↔ ∀ c : Fin n, (x c).val = k - 1 := by
  have : NeZero k := ⟨by omega⟩
  constructor
  · intro hsol c
    have hle : ∀ d ∈ (Finset.univ : Finset (Fin n)), (x d).val ≤ k - 1 := by
      intro d _
      have hlt : (x d).val < k := ZMod.val_lt (x d)
      omega
    have hsum : ∑ d ∈ (Finset.univ : Finset (Fin n)), (x d).val =
        ∑ _d ∈ (Finset.univ : Finset (Fin n)), (k - 1) := by
      simpa [IsSolved, stateSum] using hsol
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum c (Finset.mem_univ c)
  · intro hall
    simp [IsSolved, stateSum, hall]

/-- For $1 \le k$, a configuration is solved if and only if it equals `targetConfig n k`. -/
@[simp]
theorem isSolved_iff_eq_targetConfig {n k : ℕ} (hk : 1 ≤ k) (x : Fin n → ZMod k) :
    IsSolved x ↔ x = targetConfig n k := by
  have : NeZero k := ⟨by omega⟩
  rw [isSolved_iff_forall_val_eq hk, funext_iff]
  refine forall_congr' fun c ↦ ?_
  rw [targetConfig_apply, ← val_targetState hk]
  exact (ZMod.val_injective k).eq_iff

/-- For $1 \le k$, `targetConfig n k` is solved. -/
theorem isSolved_targetConfig {n k : ℕ} (hk : 1 ≤ k) : IsSolved (targetConfig n k) := by
  simp [hk]

/-- Move sequence `ms` solves the $(n, m, k)$ hypercup problem when each move rotates $m$
hypercups and applying `ms` from the all-zero initial configuration yields `targetConfig n k`. -/
def Solves (n m k : ℕ) (ms : List (Finset (Fin n))) : Prop :=
  IsValidMoveSeq m ms ∧ applyMoves (0 : Fin n → ZMod k) ms = targetConfig n k

/-- Definitional unfolding of `Solves`. -/
theorem solves_def (n m k : ℕ) (ms : List (Finset (Fin n))) :
    Solves n m k ms ↔
      IsValidMoveSeq m ms ∧ applyMoves (0 : Fin n → ZMod k) ms = targetConfig n k :=
  Iff.rfl

/-- Decidability of `Solves n m k ms`. -/
instance instDecidableSolves (n m k : ℕ) (ms : List (Finset (Fin n))) :
    Decidable (Solves n m k ms) :=
  inferInstanceAs
    (Decidable (IsValidMoveSeq m ms ∧ applyMoves (0 : Fin n → ZMod k) ms = targetConfig n k))

/-- For $1 \le k$, `Solves n m k ms` is equivalent to `ms` being a valid `m`-move sequence whose
resulting configuration satisfies `IsSolved`. -/
theorem solves_iff_isSolved {n m k : ℕ} (hk : 1 ≤ k) (ms : List (Finset (Fin n))) :
    Solves n m k ms ↔ IsValidMoveSeq m ms ∧ IsSolved (applyMoves (0 : Fin n → ZMod k) ms) := by
  simp [Solves, hk]

/-- For $1 \le k$, a move sequence solves the $(n, m, k)$ hypercup problem if and only if it is
valid for step size $m$ and every cup is rotated congruent to $k - 1$ modulo $k$ times. -/
theorem solves_iff_forall_cupRotations_mod {n m k : ℕ} (hk : 1 ≤ k)
    (ms : List (Finset (Fin n))) :
    Solves n m k ms ↔ IsValidMoveSeq m ms ∧ ∀ c : Fin n, cupRotations ms c % k = k - 1 := by
  have : NeZero k := ⟨by omega⟩
  rw [solves_def, funext_iff]
  refine and_congr_right' (forall_congr' fun c ↦ ?_)
  rw [applyMoves_zero_apply, targetConfig_apply, ← (ZMod.val_injective k).eq_iff,
    ZMod.val_natCast, val_targetState hk]

/-- The $(n, m, k)$ hypercup problem is solvable in `r` moves when some move sequence of length
`r` solves it. -/
def SolvesIn (n m k r : ℕ) : Prop :=
  ∃ ms : List (Finset (Fin n)), ms.length = r ∧ Solves n m k ms

/-- Definitional unfolding of `SolvesIn`. -/
theorem solvesIn_def (n m k r : ℕ) :
    SolvesIn n m k r ↔ ∃ ms : List (Finset (Fin n)), ms.length = r ∧ Solves n m k ms :=
  Iff.rfl

/-- Equivalent `Fin r`-indexed formulation of `SolvesIn n m k r`. -/
theorem solvesIn_iff_fin (n m k r : ℕ) :
    SolvesIn n m k r ↔
      ∃ f : Fin r → Finset (Fin n),
        (∀ i, (f i).card = m) ∧
        applyMoves (0 : Fin n → ZMod k) (List.ofFn f) = targetConfig n k := by
  constructor
  · rintro ⟨ms, rfl, hvalid, happ⟩
    refine ⟨fun i ↦ ms[i], fun i ↦ hvalid ms[i] (List.getElem_mem _), ?_⟩
    simpa using happ
  · rintro ⟨f, hcard, happ⟩
    refine ⟨List.ofFn f, List.length_ofFn, ?_, happ⟩
    rw [isValidMoveSeq_def, List.forall_mem_ofFn_iff]
    exact hcard

/-- Any solving sequence `ms` witnesses `SolvesIn n m k ms.length`. -/
theorem Solves.solvesIn {n m k : ℕ} {ms : List (Finset (Fin n))} (h : Solves n m k ms) :
    SolvesIn n m k ms.length :=
  ⟨ms, rfl, h⟩

/-- The $(n, m, k)$ hypercup problem is solvable when there exists a solving move sequence. -/
def IsSolvable (n m k : ℕ) : Prop :=
  ∃ ms : List (Finset (Fin n)), Solves n m k ms

/-- Definitional unfolding of `IsSolvable`. -/
theorem isSolvable_def (n m k : ℕ) :
    IsSolvable n m k ↔ ∃ ms : List (Finset (Fin n)), Solves n m k ms :=
  Iff.rfl

@[simp]
theorem isSolvable_iff_exists_solvesIn (n m k : ℕ) :
    IsSolvable n m k ↔ ∃ r : ℕ, SolvesIn n m k r := by
  constructor
  · rintro ⟨ms, h⟩
    exact ⟨ms.length, ms, rfl, h⟩
  · rintro ⟨_, ms, _, h⟩
    exact ⟨ms, h⟩

/-- Any solving move sequence witnesses `IsSolvable n m k`. -/
theorem Solves.isSolvable {n m k : ℕ} {ms : List (Finset (Fin n))} (h : Solves n m k ms) :
    IsSolvable n m k :=
  ⟨ms, h⟩

/-- Solvability in `r` moves implies `IsSolvable n m k`. -/
theorem SolvesIn.isSolvable {n m k r : ℕ} (h : SolvesIn n m k r) : IsSolvable n m k :=
  (isSolvable_iff_exists_solvesIn n m k).mpr ⟨r, h⟩

/-! ### Divisibility condition, reset condition, and rational ceiling helpers -/

/-- The divisibility condition $m \mid (n(k - 1) + j k)$ for total reset count $j$. -/
def DivisibilityCondition (n m k j : ℕ) : Prop :=
  m ∣ n * (k - 1) + j * k

/-- Definitional unfolding of `DivisibilityCondition`. -/
theorem divisibilityCondition_def (n m k j : ℕ) :
    DivisibilityCondition n m k j ↔ m ∣ n * (k - 1) + j * k :=
  Iff.rfl

@[simp, grind =]
theorem divisibilityCondition_iff (n m k j : ℕ) :
    DivisibilityCondition n m k j ↔ m ∣ n * (k - 1) + j * k :=
  Iff.rfl

/-- The reset condition $(k - 1) + k \lceil j / n \rceil \le (n(k - 1) + j k) / m$ for total
reset count $j$. -/
def ResetCondition (n m k j : ℕ) : Prop :=
  (k - 1) + k * ⌈(j : ℚ) / (n : ℚ)⌉₊ ≤ (n * (k - 1) + j * k) / m

/-- Definitional unfolding of `ResetCondition`. -/
theorem resetCondition_def (n m k j : ℕ) :
    ResetCondition n m k j ↔
      (k - 1) + k * ⌈(j : ℚ) / (n : ℚ)⌉₊ ≤ (n * (k - 1) + j * k) / m :=
  Iff.rfl

@[simp, grind =]
theorem resetCondition_iff (n m k j : ℕ) :
    ResetCondition n m k j ↔
      (k - 1) + k * ⌈(j : ℚ) / (n : ℚ)⌉₊ ≤ (n * (k - 1) + j * k) / m :=
  Iff.rfl

/-- Ceiling of `0 / n` in `ℚ` is `0`. -/
theorem nat_ceil_div_zero_left (n : ℕ) : ⌈(0 : ℚ) / (n : ℚ)⌉₊ = 0 := by
  simp

/-- For $0 < n$, the rational ceiling $\lceil j / n \rceil$ is at most $q$ if and only if
$j \le q n$. -/
theorem nat_ceil_div_le_iff {j n q : ℕ} (hn : 0 < n) :
    ⌈(j : ℚ) / (n : ℚ)⌉₊ ≤ q ↔ j ≤ q * n := by
  have hn' : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  rw [Nat.ceil_le, div_le_iff₀ hn', ← Nat.cast_mul, Nat.cast_le]

/-- For $0 < n$, $q < \lceil j / n \rceil$ if and only if $q n < j$. -/
theorem lt_nat_ceil_div_iff {j n q : ℕ} (hn : 0 < n) :
    q < ⌈(j : ℚ) / (n : ℚ)⌉₊ ↔ q * n < j := by
  rw [← not_le, nat_ceil_div_le_iff hn, not_le]

/-- Exact natural-number division formula $\lceil j / n \rceil = (j + n - 1) / n$ for $0 < n$. -/
theorem nat_ceil_div_eq (j : ℕ) {n : ℕ} (hn : 0 < n) :
    ⌈(j : ℚ) / (n : ℚ)⌉₊ = (j + n - 1) / n := by
  apply le_antisymm
  · rw [nat_ceil_div_le_iff hn]
    have hdiv := Nat.div_add_mod (j + n - 1) n
    have hmod : (j + n - 1) % n < n := Nat.mod_lt _ hn
    have hmul : (j + n - 1) / n * n = n * ((j + n - 1) / n) := Nat.mul_comm _ _
    omega
  · rw [Nat.div_le_iff_le_mul_add_pred hn]
    have hle : j ≤ ⌈(j : ℚ) / (n : ℚ)⌉₊ * n := (nat_ceil_div_le_iff hn).mp le_rfl
    have hmul : n * ⌈(j : ℚ) / (n : ℚ)⌉₊ = ⌈(j : ℚ) / (n : ℚ)⌉₊ * n := Nat.mul_comm _ _
    omega

/-- For $0 < j$ and $0 < n$, the ceiling $\lceil j / n \rceil$ is positive. -/
theorem nat_ceil_div_pos {j n : ℕ} (hj : 0 < j) (hn : 0 < n) :
    0 < ⌈(j : ℚ) / (n : ℚ)⌉₊ := by
  rw [lt_nat_ceil_div_iff hn]
  simpa using hj

/-- Upper bound $j \le \lceil j / n \rceil n$ for $0 < n$. -/
theorem le_nat_ceil_div_mul {j n : ℕ} (hn : 0 < n) :
    j ≤ ⌈(j : ℚ) / (n : ℚ)⌉₊ * n :=
  (nat_ceil_div_le_iff hn).mp le_rfl

/-- Strict lower bound $(\lceil j / n \rceil - 1) n < j$ when $0 < j$ and $0 < n$. -/
theorem nat_ceil_div_sub_one_mul_lt {j n : ℕ} (hj : 0 < j) (hn : 0 < n) :
    (⌈(j : ℚ) / (n : ℚ)⌉₊ - 1) * n < j := by
  rw [← lt_nat_ceil_div_iff hn]
  have hpos := nat_ceil_div_pos hj hn
  omega

/-- Decidability of `DivisibilityCondition n m k j`. -/
instance instDecidableDivisibilityCondition (n m k j : ℕ) :
    Decidable (DivisibilityCondition n m k j) :=
  inferInstanceAs (Decidable (m ∣ n * (k - 1) + j * k))

/-- Decidability of `ResetCondition n m k j`. -/
instance instDecidableResetCondition (n m k j : ℕ) : Decidable (ResetCondition n m k j) :=
  inferInstanceAs
    (Decidable ((k - 1) + k * ⌈(j : ℚ) / (n : ℚ)⌉₊ ≤ (n * (k - 1) + j * k) / m))

/-- For the $(12, 5, 2)$ hypercup problem with $j_\sigma = 4$, both the divisibility and reset
conditions hold with $(12(2 - 1) + 4 \cdot 2) / 5 = 4$ moves. -/
theorem divisibility_and_reset_12_5_2_4 :
    DivisibilityCondition 12 5 2 4 ∧ ResetCondition 12 5 2 4 := by
  refine ⟨by decide, ?_⟩
  rw [resetCondition_iff, nat_ceil_div_eq 4 (by omega)]
  decide

/-- For the $(8, 6, 2)$ hypercup problem with $j_\sigma = 2$, the divisibility condition holds
($(8(2 - 1) + 2 \cdot 2) / 6 = 2$), whereas the reset condition fails ($2 < 1 + 2 \lceil 2/8 \rceil
= 3$). -/
theorem divisibility_and_not_reset_8_6_2_2 :
    DivisibilityCondition 8 6 2 2 ∧ ¬ ResetCondition 8 6 2 2 := by
  refine ⟨by decide, ?_⟩
  rw [resetCondition_iff, nat_ceil_div_eq 2 (by omega)]
  decide

/-! ### Introductory three-cup trick and parity invariant -/

/-- Initial 3-cup trick configuration `![1, 0, 1]` (first and last cups upside down `1`, center cup
right side up `0`). -/
def winningCombo3 : Fin 3 → ZMod 2 :=
  ![1, 0, 1]

/-- Definitional unfolding of `winningCombo3`. -/
theorem winningCombo3_def : winningCombo3 = ![1, 0, 1] :=
  rfl

/-- Target's starting 3-cup trick configuration `![0, 1, 0]` (first and last cups right side up
`0`, center cup upside down `1`). -/
def losingCombo3 : Fin 3 → ZMod 2 :=
  ![0, 1, 0]

/-- Definitional unfolding of `losingCombo3`. -/
theorem losingCombo3_def : losingCombo3 = ![0, 1, 0] :=
  rfl

/-- Explicit 3-move trick sequence flipping the first two cups, the outside two cups, and the
first two cups again. -/
def trickMoves3 : List (Finset (Fin 3)) :=
  [{0, 1}, {0, 2}, {0, 1}]

/-- Definitional unfolding of `trickMoves3`. -/
theorem trickMoves3_def : trickMoves3 = [{0, 1}, {0, 2}, {0, 1}] :=
  rfl

/-- Flipping the outside two cups solves `winningCombo3` to all right-side-up `0` in one move. -/
theorem applyMoves_winningCombo3_singleton :
    IsValidMoveSeq 2 ([({0, 2} : Finset (Fin 3))]) ∧
      applyMoves winningCombo3 [({0, 2} : Finset (Fin 3))] = 0 := by
  refine ⟨by decide, ?_⟩
  ext c
  fin_cases c <;> decide

/-- Each move in `trickMoves3` flips exactly `2` cups, and the sequence has length `3`. -/
theorem isValidMoveSeq_trickMoves3 :
    IsValidMoveSeq 2 trickMoves3 ∧ trickMoves3.length = 3 := by
  decide

/-- The 3-move trick `trickMoves3` brings `winningCombo3` to all right-side-up `0`. -/
theorem applyMoves_winningCombo3_trickMoves3 :
    applyMoves winningCombo3 trickMoves3 = 0 := by
  ext c
  fin_cases c <;> decide

/-- Flipping the middle cup from the all right-side-up configuration produces `losingCombo3`. -/
theorem applyMove_zero_singleton_one_eq_losingCombo3 :
    applyMove (0 : Fin 3 → ZMod 2) {1} = losingCombo3 := by
  ext c
  fin_cases c <;> decide

/-- Number of right-side-up cups (state `0 : ZMod 2`) in a 2-hypercup configuration `x`. -/
def rightSideUpCount {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun c ↦ x c = 0)).card

/-- Definitional unfolding of `rightSideUpCount`. -/
theorem rightSideUpCount_def {n : ℕ} (x : Fin n → ZMod 2) :
    rightSideUpCount x = (Finset.univ.filter (fun c ↦ x c = 0)).card :=
  rfl

@[simp, grind =]
theorem rightSideUpCount_zero (n : ℕ) : rightSideUpCount (0 : Fin n → ZMod 2) = n := by
  simp [rightSideUpCount]

/-- `losingCombo3` has `2` right-side-up cups. -/
theorem rightSideUpCount_losingCombo3 : rightSideUpCount losingCombo3 = 2 := by
  decide

private lemma rotateCup_zmod2_eq_zero_iff (s : ZMod 2) : rotateCup s = 0 ↔ s ≠ 0 := by
  revert s
  decide

/-- Flipping any `2` cups changes the number of right-side-up cups by `2`, `-2`, or `0`. -/
theorem rightSideUpCount_applyMove_sub {n : ℕ} (x : Fin n → ZMod 2) {S : Finset (Fin n)}
    (hS : S.card = 2) :
    (rightSideUpCount (applyMove x S) : ℤ) - (rightSideUpCount x : ℤ) = 2 ∨
      (rightSideUpCount (applyMove x S) : ℤ) - (rightSideUpCount x : ℤ) = -2 ∨
      (rightSideUpCount (applyMove x S) : ℤ) - (rightSideUpCount x : ℤ) = 0 := by
  let U : Finset (Fin n) := Finset.univ \ S
  have huniv : (Finset.univ : Finset (Fin n)) = U ∪ S := by
    ext c
    simp [U]
  have hdisj : Disjoint U S := Finset.sdiff_disjoint
  have hbefore : rightSideUpCount x =
      (U.filter (fun c ↦ x c = 0)).card + (S.filter (fun c ↦ x c = 0)).card := by
    rw [rightSideUpCount_def, huniv, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))]
  have hafter : rightSideUpCount (applyMove x S) =
      (U.filter (fun c ↦ x c = 0)).card + (S.filter (fun c ↦ x c ≠ 0)).card := by
    rw [rightSideUpCount_def, huniv, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))]
    congr 1
    · congr 1
      ext c
      simp only [Finset.mem_filter, U, Finset.mem_sdiff, and_congr_right_iff]
      intro hc
      rw [applyMove_of_notMem x hc.2]
    · congr 1
      ext c
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro hc
      rw [applyMove_of_mem x hc, rotateCup_zmod2_eq_zero_iff]
  have hpart : (S.filter (fun c ↦ x c = 0)).card + (S.filter (fun c ↦ x c ≠ 0)).card = 2 := by
    have hSunion : S = S.filter (fun c ↦ x c = 0) ∪ S.filter (fun c ↦ x c ≠ 0) := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h0 : x c = 0 <;> simp [h0]
    have hSdisj : Disjoint (S.filter (fun c ↦ x c = 0)) (S.filter (fun c ↦ x c ≠ 0)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    rw [← Finset.card_union_of_disjoint hSdisj, ← hSunion, hS]
  omega

/-- Any single 2-cup flip preserves the parity of `rightSideUpCount`. -/
theorem even_rightSideUpCount_applyMove_iff {n : ℕ} (x : Fin n → ZMod 2) {S : Finset (Fin n)}
    (hS : S.card = 2) :
    Even (rightSideUpCount (applyMove x S)) ↔ Even (rightSideUpCount x) := by
  rw [← Int.even_natCast, ← Int.even_natCast]
  have hdiff := rightSideUpCount_applyMove_sub x hS
  have heq : (rightSideUpCount (applyMove x S) : ℤ) =
      (rightSideUpCount x : ℤ) +
        ((rightSideUpCount (applyMove x S) : ℤ) - (rightSideUpCount x : ℤ)) := by ring
  rcases hdiff with h2 | hm2 | h0
  · rw [heq, h2, Int.even_add]
    simp
  · rw [heq, hm2, Int.even_add]
    simp
  · rw [heq, h0, add_zero]

/-- Any sequence of 2-cup flips preserves the parity of `rightSideUpCount`. -/
theorem even_rightSideUpCount_applyMoves_iff {n : ℕ} (x : Fin n → ZMod 2)
    {ms : List (Finset (Fin n))} (hms : IsValidMoveSeq 2 ms) :
    Even (rightSideUpCount (applyMoves x ms)) ↔ Even (rightSideUpCount x) := by
  induction ms generalizing x with
  | nil => simp
  | cons S ms ih =>
    obtain ⟨hS, hms'⟩ := (isValidMoveSeq_cons 2 S ms).mp hms
    rw [applyMoves_cons, ih (applyMove x S) hms', even_rightSideUpCount_applyMove_iff x hS]

/-- No sequence of 2-cup flips can bring `losingCombo3` (`2` right-side-up cups) to the all
right-side-up configuration `0` (`3` right-side-up cups). -/
theorem applyMoves_losingCombo3_ne_zero {ms : List (Finset (Fin 3))}
    (hms : IsValidMoveSeq 2 ms) : applyMoves losingCombo3 ms ≠ 0 := by
  intro h0
  have heven : Even (rightSideUpCount (applyMoves losingCombo3 ms)) := by
    rw [even_rightSideUpCount_applyMoves_iff losingCombo3 hms, rightSideUpCount_losingCombo3]
    decide
  rw [h0, rightSideUpCount_zero] at heven
  exact absurd heven (by decide)

/-! ### Equal-block splitting construction when $m \mid n$ -/

/-- The `b`-th contiguous block `{b * m, ..., (b + 1) * m - 1}` of hypercups in `Fin n`. -/
def blockMove (n m : ℕ) (b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun c : Fin n ↦ b * m ≤ c.val ∧ c.val < (b + 1) * m)

/-- Definitional unfolding of `blockMove`. -/
theorem blockMove_def (n m b : ℕ) :
    blockMove n m b =
      Finset.univ.filter (fun c : Fin n ↦ b * m ≤ c.val ∧ c.val < (b + 1) * m) :=
  rfl

@[simp, grind =]
theorem mem_blockMove {n m b : ℕ} {c : Fin n} :
    c ∈ blockMove n m b ↔ b * m ≤ c.val ∧ c.val < (b + 1) * m := by
  simp [blockMove]

/-- When `(b + 1) * m ≤ n`, the `b`-th block `blockMove n m b` contains exactly `m` hypercups. -/
theorem card_blockMove {n m b : ℕ} (hb : (b + 1) * m ≤ n) :
    (blockMove n m b).card = m := by
  have hmap : (blockMove n m b).map Fin.valEmbedding = Finset.Ico (b * m) ((b + 1) * m) := by
    ext x
    simp only [Finset.mem_map, mem_blockMove, Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact hc
    · rintro ⟨hlo, hhi⟩
      exact ⟨⟨x, by omega⟩, ⟨hlo, hhi⟩, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ico]
  have hmul : (b + 1) * m = b * m + m := Nat.succ_mul b m
  omega

/-- Group-splitting move sequence for $m \mid n$: partition `Fin n` into `n / m` contiguous blocks
of size `m` and rotate each block `k - 1` times. -/
def groupSplitMoves (n m k : ℕ) : List (Finset (Fin n)) :=
  (List.range (n / m)).flatMap (fun b ↦ List.replicate (k - 1) (blockMove n m b))

/-- Definitional unfolding of `groupSplitMoves`. -/
theorem groupSplitMoves_def (n m k : ℕ) :
    groupSplitMoves n m k =
      (List.range (n / m)).flatMap (fun b ↦ List.replicate (k - 1) (blockMove n m b)) :=
  rfl

@[simp, grind =]
theorem length_groupSplitMoves_eq (n m k : ℕ) :
    (groupSplitMoves n m k).length = (n / m) * (k - 1) := by
  simp [groupSplitMoves, List.length_flatMap, List.map_const']

/-- When $1 \le m$ and $m \mid n$, `groupSplitMoves n m k` has length $n(k - 1) / m$. -/
theorem length_groupSplitMoves {n m k : ℕ} (hm : 1 ≤ m) (hdvd : m ∣ n) :
    (groupSplitMoves n m k).length = n * (k - 1) / m := by
  rcases hdvd with ⟨q, rfl⟩
  rw [length_groupSplitMoves_eq, Nat.mul_div_right q hm, mul_assoc,
    Nat.mul_div_right (q * (k - 1)) hm]

/-- When $m \mid n$, every move in `groupSplitMoves n m k` has cardinality $m$. -/
theorem isValidMoveSeq_groupSplitMoves {n m k : ℕ} (hdvd : m ∣ n) :
    IsValidMoveSeq m (groupSplitMoves n m k) := by
  rw [isValidMoveSeq_def, groupSplitMoves_def]
  intro S hS
  rw [List.mem_flatMap] at hS
  rcases hS with ⟨b, hb, hSrep⟩
  rw [List.mem_range] at hb
  have hSeq : S = blockMove n m b := List.eq_of_mem_replicate hSrep
  rw [hSeq]
  apply card_blockMove
  have hbm : (b + 1) * m ≤ (n / m) * m := Nat.mul_le_mul_right m (by omega)
  rwa [Nat.div_mul_cancel hdvd] at hbm

private lemma mem_blockMove_iff_eq_div {n m b : ℕ} (hm : 1 ≤ m) (c : Fin n) :
    c ∈ blockMove n m b ↔ b = c.val / m := by
  rw [mem_blockMove]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hdiv := Nat.div_add_mod c.val m
    have hmod : c.val % m < m := Nat.mod_lt c.val hm
    have h1 : m * (c.val / m) = (c.val / m) * m := Nat.mul_comm _ _
    have h2 : (b + 1) * m = b * m + m := Nat.succ_mul b m
    have hlt1 : b < c.val / m + 1 := by
      apply Nat.lt_of_mul_lt_mul_right (a := m)
      rw [Nat.succ_mul]
      omega
    have hlt2 : c.val / m < b + 1 := by
      apply Nat.lt_of_mul_lt_mul_right (a := m)
      omega
    omega
  · rintro rfl
    have hdiv := Nat.div_add_mod c.val m
    have hmod : c.val % m < m := Nat.mod_lt c.val hm
    have h1 : m * (c.val / m) = (c.val / m) * m := Nat.mul_comm _ _
    have h2 : (c.val / m + 1) * m = (c.val / m) * m + m := Nat.succ_mul _ m
    omega

private lemma sum_map_range_ite_eq_zero {N k₀ v : ℕ} (hk : N ≤ k₀) :
    ((List.range N).map (fun b ↦ if b = k₀ then v else 0)).sum = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
    have hne : N ≠ k₀ := by omega
    simp [hne]

private lemma sum_map_range_ite_eq {N k₀ : ℕ} (v : ℕ) (hk : k₀ < N) :
    ((List.range N).map (fun b ↦ if b = k₀ then v else 0)).sum = v := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases heq : N = k₀
    · subst heq
      rw [sum_map_range_ite_eq_zero le_rfl]
      simp
    · rw [ih (by omega)]
      simp [heq]

/-- When $1 \le m$ and $m \mid n$, `groupSplitMoves n m k` rotates every hypercup exactly $k - 1$
times. -/
theorem cupRotations_groupSplitMoves {n m k : ℕ} (hm : 1 ≤ m) (hdvd : m ∣ n)
    (c : Fin n) : cupRotations (groupSplitMoves n m k) c = k - 1 := by
  let cv : ℕ := c.val
  have hlt : c.val / m < n / m := by
    change cv / m < n / m
    rcases hdvd with ⟨q, hq⟩
    have hc : cv < m * q := hq ▸ c.isLt
    rw [hq, Nat.mul_div_right q hm]
    by_contra hge
    have hle : m * q ≤ m * (cv / m) := Nat.mul_le_mul_left m (Nat.le_of_not_lt hge)
    have hdiv : m * (cv / m) ≤ cv := Nat.mul_div_le cv m
    omega
  have hflat : ∀ l : List ℕ,
      cupRotations (l.flatMap (fun b ↦ List.replicate (k - 1) (blockMove n m b))) c =
        (l.map (fun b ↦ if b = c.val / m then k - 1 else 0)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      simp [List.flatMap_cons, ih, mem_blockMove_iff_eq_div hm c]
  rw [groupSplitMoves_def, hflat]
  exact sum_map_range_ite_eq (k - 1) hlt

/-- When $1 \le m$, $1 \le k$, and $m \mid n$, `groupSplitMoves n m k` solves the $(n, m, k)$
hypercup problem. -/
theorem solves_groupSplitMoves {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hdvd : m ∣ n) :
    Solves n m k (groupSplitMoves n m k) := by
  rw [solves_iff_forall_cupRotations_mod hk]
  refine ⟨isValidMoveSeq_groupSplitMoves hdvd, fun c ↦ ?_⟩
  rw [cupRotations_groupSplitMoves hm hdvd c]
  exact Nat.mod_eq_of_lt (by omega)

/-- When $1 \le m$, $1 \le k$, and $m \mid n$, the $(n, m, k)$ hypercup problem is solvable in
$n(k - 1) / m$ moves. -/
theorem solvesIn_div_of_dvd {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hdvd : m ∣ n) :
    SolvesIn n m k (n * (k - 1) / m) :=
  ⟨groupSplitMoves n m k, length_groupSplitMoves hm hdvd, solves_groupSplitMoves hm hk hdvd⟩

/-- When $1 \le m$, $1 \le k$, and $m \mid n$, the $(n, m, k)$ hypercup problem is solvable. -/
theorem isSolvable_of_dvd {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hdvd : m ∣ n) :
    IsSolvable n m k :=
  (solvesIn_div_of_dvd hm hk hdvd).isSolvable

/-- Any move sequence solving the $(n, m, k)$ hypercup problem with $1 \le k$ satisfies
$n(k - 1) \le \mathrm{length}(ms) \cdot m$. -/
theorem mul_pred_le_length_mul_of_solves {n m k : ℕ} {ms : List (Finset (Fin n))}
    (hk : 1 ≤ k) (h : Solves n m k ms) : n * (k - 1) ≤ ms.length * m := by
  have : NeZero k := ⟨by omega⟩
  calc
    n * (k - 1) = stateSum (targetConfig n k) := (stateSum_targetConfig hk).symm
    _ = stateSum (applyMoves (0 : Fin n → ZMod k) ms) := by rw [h.2]
    _ = ∑ c : Fin n, (cupRotations ms c % k) := by
      simp [stateSum, ZMod.val_natCast]
    _ ≤ ∑ c : Fin n, cupRotations ms c :=
      Finset.sum_le_sum fun c _ ↦ Nat.mod_le (cupRotations ms c) k
    _ = ms.length * m := sum_cupRotations h.1

/-- Any move sequence solving the $(n, m, k)$ hypercup problem with $1 \le k$ uses at least
$n(k - 1) / m$ moves. -/
theorem div_le_length_of_solves {n m k : ℕ} {ms : List (Finset (Fin n))}
    (hk : 1 ≤ k) (h : Solves n m k ms) : n * (k - 1) / m ≤ ms.length :=
  Nat.div_le_of_le_mul <| by
    rw [Nat.mul_comm m ms.length]
    exact mul_pred_le_length_mul_of_solves hk h

end Hypercup
