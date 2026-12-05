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

public import Papers.arxiv_2606_27148.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# State-Sum Invariants, Reset Bounds, and Necessity Conditions for Hypercups

State-sum tracking across moves, per-move and per-cup reset accounting, necessity of the greatest
common divisor condition $\gcd(m, k) \mid n$, and necessity of the divisibility and reset
conditions for the $(n, m, k)$ hypercup rotation problem from Micah Dykhuis, Lauren Keough, and
Sydney Lipton, *Hypercups: Flipping Cups With More Than Two Sides* (`arXiv:2606.27148v1`).

## Main declarations

- **Per-move and sequence reset counts**: `Hypercup.moveResets`, `Hypercup.moveResets_le_card`,
  `Hypercup.moveResets_le_of_card_eq`, `Hypercup.moveResets_zero`, `Hypercup.seqMoveResets`,
  `Hypercup.length_seqMoveResets`, `Hypercup.le_of_mem_seqMoveResets`,
  `Hypercup.getElem_seqMoveResets_le`, `Hypercup.totalResets`.
- **State-sum evolution across moves**: `Hypercup.stateSum_applyMove_int`,
  `Hypercup.stateSum_applyMove_sub_eq`, `Hypercup.exists_stateSum_applyMove_sub`,
  `Hypercup.stateSum_applyMoves_int`, `Hypercup.stateSum_applyMoves_zero_eq_sum`,
  `Hypercup.exists_stateSum_applyMoves_zero_eq_sum`, `Hypercup.stateSum_applyMoves_eq_sub_sum`,
  `Hypercup.stateSum_applyMoves_zero_int`,
  `Hypercup.length_mul_eq_mul_pred_add_totalResets_mul`.
- **Forward direction of solvability**: `Hypercup.gcd_dvd_of_solves`,
  `Hypercup.gcd_dvd_of_isSolvable`.
- **Per-cup reset accounting and necessity of divisibility and reset conditions**:
  `Hypercup.cupResets`, `Hypercup.cupRotations_eq_pred_add_mul_cupResets`,
  `Hypercup.sum_cupResets_eq_totalResets`, `Hypercup.cupResets_le_totalResets`,
  `Hypercup.exists_nat_ceil_le_cupResets`, `Hypercup.divisibility_and_reset_of_solves`,
  `Hypercup.exists_divisibility_and_reset_of_solvesIn`, `Hypercup.not_solvesIn_8_6_2_2`.

## Source correspondence

- `\label{lem:movesum}` (single-move state-sum change $m - j k$ and $r$-move sum
  $\sum_{i=1}^r (m - j_i k)$ where $j_i$ counts hypercups reset to $0$ on move $i$):
  `Hypercup.moveResets`, `Hypercup.seqMoveResets`, `Hypercup.stateSum_applyMove_int`,
  `Hypercup.stateSum_applyMove_sub_eq`, `Hypercup.exists_stateSum_applyMove_sub`,
  `Hypercup.stateSum_applyMoves_int`, `Hypercup.stateSum_applyMoves_zero_eq_sum`,
  `Hypercup.exists_stateSum_applyMoves_zero_eq_sum`.
- Forward direction of `\label{thm:bigiff}` in `\label{sec:forward}` (unlabelled proposition
  showing solvability implies $\gcd(m, k) \mid n$): `Hypercup.gcd_dvd_of_solves`,
  `Hypercup.gcd_dvd_of_isSolvable`.
- `\label{eqn:desiredr}`, `\label{eqn:ris}` (total resets $j_\sigma = \sum_{i=1}^r j_i$ and
  relation $r m = n(k - 1) + j_\sigma k$): `Hypercup.totalResets`,
  `Hypercup.stateSum_applyMoves_zero_int`,
  `Hypercup.length_mul_eq_mul_pred_add_totalResets_mul`.
- `\label{eqn:Rmoves}` and per-cup reset bound in the proof of `\label{thm:numberofmoves}`:
  `Hypercup.cupResets`, `Hypercup.cupRotations_eq_pred_add_mul_cupResets`,
  `Hypercup.sum_cupResets_eq_totalResets`, `Hypercup.exists_nat_ceil_le_cupResets`,
  `Hypercup.divisibility_and_reset_of_solves`, `Hypercup.exists_divisibility_and_reset_of_solvesIn`.
- `\label{eqn:wrong}` ($(8, 6, 2)$ hypercup impossibility in $2$ moves):
  `Hypercup.not_solvesIn_8_6_2_2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Hypercup

/-! ### Per-move and sequence reset counts -/

/-- Number of hypercups in move `S` that have canonical state value `k - 1` in configuration `x`
(and therefore reset to `0` when rotated, provided $1 \le k$). -/
def moveResets {n k : ℕ} (x : Fin n → ZMod k) (S : Finset (Fin n)) : ℕ :=
  (S.filter (fun c ↦ (x c).val = k - 1)).card

/-- Definitional unfolding of `moveResets`. -/
theorem moveResets_def {n k : ℕ} (x : Fin n → ZMod k) (S : Finset (Fin n)) :
    moveResets x S = (S.filter (fun c ↦ (x c).val = k - 1)).card :=
  rfl

@[simp, grind =]
theorem moveResets_empty {n k : ℕ} (x : Fin n → ZMod k) :
    moveResets x (∅ : Finset (Fin n)) = 0 := by
  simp [moveResets]

/-- For $2 \le k$, no hypercups reset on a move from the all-zero initial configuration. -/
theorem moveResets_zero {n k : ℕ} (hk : 2 ≤ k) (S : Finset (Fin n)) :
    moveResets (0 : Fin n → ZMod k) S = 0 := by
  rw [moveResets_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _
  simp only [Pi.zero_apply, ZMod.val_zero]
  omega

/-- The number of hypercups reset on move `S` is at most `S.card`. -/
theorem moveResets_le_card {n k : ℕ} (x : Fin n → ZMod k) (S : Finset (Fin n)) :
    moveResets x S ≤ S.card :=
  Finset.card_filter_le S _

/-- If move `S` rotates `m` hypercups, at most `m` hypercups reset on move `S`. -/
theorem moveResets_le_of_card_eq {n m k : ℕ} (x : Fin n → ZMod k) {S : Finset (Fin n)}
    (hS : S.card = m) : moveResets x S ≤ m :=
  hS ▸ moveResets_le_card x S

/-- Sequence of per-move reset counts `[j₁, ..., jᵣ]` produced when executing move sequence `ms`
from initial configuration `x`. -/
def seqMoveResets {n k : ℕ} (x : Fin n → ZMod k) : List (Finset (Fin n)) → List ℕ
  | [] => []
  | S :: ms => moveResets x S :: seqMoveResets (applyMove x S) ms

@[simp, grind =]
theorem seqMoveResets_nil {n k : ℕ} (x : Fin n → ZMod k) :
    seqMoveResets x ([] : List (Finset (Fin n))) = [] :=
  rfl

@[simp, grind =]
theorem seqMoveResets_cons {n k : ℕ} (x : Fin n → ZMod k) (S : Finset (Fin n))
    (ms : List (Finset (Fin n))) :
    seqMoveResets x (S :: ms) = moveResets x S :: seqMoveResets (applyMove x S) ms :=
  rfl

/-- Definitional unfolding of `seqMoveResets` by cases on the move list. -/
theorem seqMoveResets_def {n k : ℕ} (x : Fin n → ZMod k) (ms : List (Finset (Fin n))) :
    seqMoveResets x ms =
      match ms with
      | [] => []
      | S :: ms' => moveResets x S :: seqMoveResets (applyMove x S) ms' := by
  cases ms <;> rfl

@[simp, grind =]
theorem seqMoveResets_append {n k : ℕ} (x : Fin n → ZMod k)
    (ms₁ ms₂ : List (Finset (Fin n))) :
    seqMoveResets x (ms₁ ++ ms₂) =
      seqMoveResets x ms₁ ++ seqMoveResets (applyMoves x ms₁) ms₂ := by
  induction ms₁ generalizing x with
  | nil => simp
  | cons S ms₁ ih => simp [ih]

@[simp, grind =]
theorem length_seqMoveResets {n k : ℕ} (x : Fin n → ZMod k) (ms : List (Finset (Fin n))) :
    (seqMoveResets x ms).length = ms.length := by
  induction ms generalizing x with
  | nil => simp
  | cons S ms ih => simp [ih]

/-- For any valid `m`-cup move sequence `ms`, every per-move reset count in `seqMoveResets x ms`
is at most `m`. -/
theorem le_of_mem_seqMoveResets {n m k : ℕ} {x : Fin n → ZMod k} {ms : List (Finset (Fin n))}
    (hms : IsValidMoveSeq m ms) : ∀ j ∈ seqMoveResets x ms, j ≤ m := by
  induction ms generalizing x with
  | nil => simp
  | cons S ms ih =>
    obtain ⟨hS, hms'⟩ := (isValidMoveSeq_cons m S ms).mp hms
    intro j hj
    rw [seqMoveResets_cons, List.mem_cons] at hj
    rcases hj with rfl | hj'
    · exact moveResets_le_of_card_eq x hS
    · exact ih hms' j hj'

/-- For a valid `m`-cup move sequence `ms`, each indexed reset count `(seqMoveResets x ms)[i]` is
at most `m`. -/
theorem getElem_seqMoveResets_le {n m k : ℕ} (x : Fin n → ZMod k) {ms : List (Finset (Fin n))}
    (hms : IsValidMoveSeq m ms) (i : ℕ) (hi : i < (seqMoveResets x ms).length) :
    (seqMoveResets x ms)[i] ≤ m :=
  le_of_mem_seqMoveResets hms _ (List.getElem_mem hi)

/-- Total number of hypercup resets $j_\sigma = \sum_{i=1}^r j_i$ across move sequence `ms`
starting from the all-zero configuration of $n$ $k$-hypercups. -/
def totalResets {n k : ℕ} (ms : List (Finset (Fin n))) : ℕ :=
  (seqMoveResets (0 : Fin n → ZMod k) ms).sum

/-- Definitional unfolding of `totalResets`. -/
theorem totalResets_def {n k : ℕ} (ms : List (Finset (Fin n))) :
    totalResets (k := k) ms = (seqMoveResets (0 : Fin n → ZMod k) ms).sum :=
  rfl

@[simp, grind =]
theorem totalResets_nil (n k : ℕ) :
    totalResets (k := k) ([] : List (Finset (Fin n))) = 0 := by
  simp [totalResets]

/-! ### State-sum change across a single move and across move sequences -/

private lemma val_rotateCup_int {k : ℕ} (hk : 1 ≤ k) (s : ZMod k) :
    ((rotateCup s).val : ℤ) =
      (s.val : ℤ) + 1 - if s.val = k - 1 then (k : ℤ) else 0 := by
  rw [val_rotateCup_ite hk]
  split_ifs with hs
  · omega
  · push_cast
    ring

private lemma val_applyMove_int {n k : ℕ} (hk : 1 ≤ k) (x : Fin n → ZMod k)
    (S : Finset (Fin n)) (c : Fin n) :
    ((applyMove x S c).val : ℤ) =
      ((x c).val : ℤ) + (if c ∈ S then (1 : ℤ) else 0) -
        (if c ∈ S ∧ (x c).val = k - 1 then (k : ℤ) else 0) := by
  by_cases hc : c ∈ S
  · simp only [applyMove_of_mem x hc, hc, true_and, ↓reduceIte, val_rotateCup_int hk]
  · simp [hc]

/-- For $1 \le k$, applying move `S` to configuration `x` changes the state sum (in `ℤ`) by
$|S| - (\mathrm{moveResets}\; x\; S) \cdot k$. -/
theorem stateSum_applyMove_int {n k : ℕ} (hk : 1 ≤ k) (x : Fin n → ZMod k)
    (S : Finset (Fin n)) :
    (stateSum (applyMove x S) : ℤ) =
      (stateSum x : ℤ) + (S.card : ℤ) - (moveResets x S : ℤ) * (k : ℤ) := by
  rw [stateSum_def, stateSum_def]
  push_cast
  have hcongr : (∑ c : Fin n, ((applyMove x S c).val : ℤ)) =
      ∑ c : Fin n, (((x c).val : ℤ) + (if c ∈ S then (1 : ℤ) else 0) -
        (if c ∈ S ∧ (x c).val = k - 1 then (k : ℤ) else 0)) :=
    Finset.sum_congr rfl fun c _ ↦ val_applyMove_int hk x S c
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcard : (∑ c : Fin n, if c ∈ S then (1 : ℤ) else 0) = (S.card : ℤ) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun c : Fin n ↦ c ∈ S) = S := by
      ext c
      simp
    simp [hfilt]
  have hres : (∑ c : Fin n, if c ∈ S ∧ (x c).val = k - 1 then (k : ℤ) else 0) =
      (moveResets x S : ℤ) * (k : ℤ) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun c : Fin n ↦ c ∈ S ∧ (x c).val = k - 1) =
        S.filter (fun c ↦ (x c).val = k - 1) := by
      ext c
      simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, ← moveResets_def]
  rw [hcard, hres]

/-- For $1 \le k$ and any move `S` of cardinality `m`, applying `S` changes `stateSum` (in `ℤ`)
by $m - (\mathrm{moveResets}\; x\; S) \cdot k$. -/
theorem stateSum_applyMove_sub_eq {n m k : ℕ} (hk : 1 ≤ k) (x : Fin n → ZMod k)
    {S : Finset (Fin n)} (hS : S.card = m) :
    (stateSum (applyMove x S) : ℤ) - (stateSum x : ℤ) =
      (m : ℤ) - (moveResets x S : ℤ) * (k : ℤ) := by
  rw [stateSum_applyMove_int hk x S, hS]
  ring

/-- For $1 \le k$ and any move `S` of cardinality `m`, there exists $j \in \mathbb{N}$ with
$j \le m$ equal to the number of hypercups reset to $0$ on move `S` such that move `S` adds
$m - j k$ to the state sum. -/
theorem exists_stateSum_applyMove_sub {n m k : ℕ} (hk : 1 ≤ k) (x : Fin n → ZMod k)
    {S : Finset (Fin n)} (hS : S.card = m) :
    ∃ j : ℕ, j ≤ m ∧ j = moveResets x S ∧
      (stateSum (applyMove x S) : ℤ) - (stateSum x : ℤ) = (m : ℤ) - (j : ℤ) * (k : ℤ) :=
  ⟨moveResets x S, moveResets_le_of_card_eq x hS, rfl, stateSum_applyMove_sub_eq hk x hS⟩

/-- From any initial configuration `x` with $1 \le k$, executing a valid `m`-cup move sequence `ms`
changes the state sum by $\sum_{i} (m - j_i k)$, where $j_i$ is the number of hypercups reset on
move $i$. -/
theorem stateSum_applyMoves_int {n m k : ℕ} (hk : 1 ≤ k) (x : Fin n → ZMod k)
    {ms : List (Finset (Fin n))} (hms : IsValidMoveSeq m ms) :
    (stateSum (applyMoves x ms) : ℤ) =
      (stateSum x : ℤ) +
        ∑ i : Fin ms.length, ((m : ℤ) - ((seqMoveResets x ms)[i.val]'(by simp) : ℤ) * (k : ℤ)) := by
  induction ms generalizing x with
  | nil => simp
  | cons S ms ih =>
    obtain ⟨hS, hms'⟩ := (isValidMoveSeq_cons m S ms).mp hms
    have hrhs :
        (∑ i : Fin (S :: ms).length,
          ((m : ℤ) -
            ((seqMoveResets x (S :: ms))[i.val]'(by rw [length_seqMoveResets]; exact i.isLt) :
              ℤ) * (k : ℤ))) =
        ((m : ℤ) - (moveResets x S : ℤ) * (k : ℤ)) +
          ∑ i : Fin ms.length,
            ((m : ℤ) - ((seqMoveResets (applyMove x S) ms)[i.val]'(by simp) : ℤ) * (k : ℤ)) :=
      Fin.sum_univ_succ fun i : Fin (ms.length + 1) ↦
        (m : ℤ) -
          ((seqMoveResets x (S :: ms))[i.val]'(by
            rw [length_seqMoveResets, List.length_cons]; exact i.isLt) : ℤ) * (k : ℤ)
    rw [applyMoves_cons, ih (applyMove x S) hms', stateSum_applyMove_int hk x S, hS, hrhs]
    ring

/-- Starting from the all-zero configuration with $1 \le k$, after any valid `m`-cup move sequence
`ms`, the state sum equals $\sum_{i} (m - j_i k)$ where $j_i$ is the number of hypercups reset to
$0$ on move $i$. -/
theorem stateSum_applyMoves_zero_eq_sum {n m k : ℕ} (hk : 1 ≤ k)
    {ms : List (Finset (Fin n))} (hms : IsValidMoveSeq m ms) :
    (stateSum (applyMoves (0 : Fin n → ZMod k) ms) : ℤ) =
      ∑ i : Fin ms.length,
        ((m : ℤ) - ((seqMoveResets (0 : Fin n → ZMod k) ms)[i.val]'(by simp) : ℤ) * (k : ℤ)) := by
  rw [stateSum_applyMoves_int hk (0 : Fin n → ZMod k) hms, stateSum_zero]
  simp

/-- Starting from the all-zero configuration with $1 \le k$, after any valid `m`-cup move sequence
`ms`, there exist per-move reset counts $j_i \le m$ (equal to the entries of
`seqMoveResets 0 ms`) such that the state sum equals $\sum_i (m - j_i k)$. -/
theorem exists_stateSum_applyMoves_zero_eq_sum {n m k : ℕ} (hk : 1 ≤ k)
    {ms : List (Finset (Fin n))} (hms : IsValidMoveSeq m ms) :
    ∃ j : Fin ms.length → ℕ,
      (∀ i, j i ≤ m) ∧
      (∀ i, j i = (seqMoveResets (0 : Fin n → ZMod k) ms)[i.val]'(by simp)) ∧
      (stateSum (applyMoves (0 : Fin n → ZMod k) ms) : ℤ) =
        ∑ i : Fin ms.length, ((m : ℤ) - (j i : ℤ) * (k : ℤ)) :=
  ⟨fun i ↦ (seqMoveResets (0 : Fin n → ZMod k) ms)[i.val]'(by simp),
    fun i ↦ getElem_seqMoveResets_le (0 : Fin n → ZMod k) hms i.val (by simp),
    fun _ ↦ rfl,
    stateSum_applyMoves_zero_eq_sum hk hms⟩

/-- From any configuration `x` with $1 \le k$, executing a valid `m`-cup move sequence `ms` yields
state sum $(s_0 : \mathbb{Z}) + r m - (\sum_i j_i) k$. -/
theorem stateSum_applyMoves_eq_sub_sum {n m k : ℕ} (hk : 1 ≤ k) (x : Fin n → ZMod k)
    {ms : List (Finset (Fin n))} (hms : IsValidMoveSeq m ms) :
    (stateSum (applyMoves x ms) : ℤ) =
      (stateSum x : ℤ) + (ms.length : ℤ) * (m : ℤ) -
        ((seqMoveResets x ms).sum : ℤ) * (k : ℤ) := by
  induction ms generalizing x with
  | nil => simp
  | cons S ms ih =>
    obtain ⟨hS, hms'⟩ := (isValidMoveSeq_cons m S ms).mp hms
    rw [applyMoves_cons, ih (applyMove x S) hms', stateSum_applyMove_int hk x S, hS,
      seqMoveResets_cons, List.sum_cons, List.length_cons]
    push_cast
    ring

/-- Starting from the all-zero configuration with $1 \le k$, executing a valid `m`-cup move
sequence `ms` yields state sum $r m - j_\sigma k$ in $\mathbb{Z}$, where $r = \mathrm{length}(ms)$
and $j_\sigma = \mathrm{totalResets}\; ms$. -/
theorem stateSum_applyMoves_zero_int {n m k : ℕ} (hk : 1 ≤ k)
    {ms : List (Finset (Fin n))} (hms : IsValidMoveSeq m ms) :
    (stateSum (applyMoves (0 : Fin n → ZMod k) ms) : ℤ) =
      (ms.length : ℤ) * (m : ℤ) - (totalResets (k := k) ms : ℤ) * (k : ℤ) := by
  rw [stateSum_applyMoves_eq_sub_sum hk (0 : Fin n → ZMod k) hms, stateSum_zero, totalResets_def]
  ring

/-- For $1 \le k$, any move sequence `ms` solving the $(n, m, k)$ hypercup problem satisfies
$\mathrm{length}(ms) \cdot m = n(k - 1) + (\mathrm{totalResets}\; ms) \cdot k$. -/
theorem length_mul_eq_mul_pred_add_totalResets_mul {n m k : ℕ} {ms : List (Finset (Fin n))}
    (hk : 1 ≤ k) (h : Solves n m k ms) :
    ms.length * m = n * (k - 1) + totalResets (k := k) ms * k := by
  obtain ⟨hms, happ⟩ := (solves_def n m k ms).mp h
  have hint := stateSum_applyMoves_zero_int hk hms
  rw [happ, stateSum_targetConfig hk] at hint
  apply Int.ofNat_inj.mp
  push_cast at hint ⊢
  linarith

/-! ### Forward direction of solvability ($\gcd(m, k) \mid n$) -/

/-- If move sequence `ms` solves the $(n, m, k)$ hypercup problem with $1 \le k$, then
$\gcd(m, k) \mid n$. -/
theorem gcd_dvd_of_solves {n m k : ℕ} {ms : List (Finset (Fin n))}
    (hk : 1 ≤ k) (h : Solves n m k ms) : Nat.gcd m k ∣ n := by
  have hmul := length_mul_eq_mul_pred_add_totalResets_mul hk h
  have hnk : n * (k - 1) + n = n * k := by
    calc
      n * (k - 1) + n = n * (k - 1) + n * 1 := by ring
      _ = n * (k - 1 + 1) := (Nat.mul_add n (k - 1) 1).symm
      _ = n * k := by rw [Nat.sub_add_cancel hk]
  have hlin : ms.length * m + n = (n + totalResets (k := k) ms) * k := by
    calc
      ms.length * m + n = n * (k - 1) + totalResets (k := k) ms * k + n := by rw [hmul]
      _ = (n * (k - 1) + n) + totalResets (k := k) ms * k := by ring
      _ = n * k + totalResets (k := k) ms * k := by rw [hnk]
      _ = (n + totalResets (k := k) ms) * k := by ring
  have hd_m : Nat.gcd m k ∣ ms.length * m := dvd_mul_of_dvd_right (Nat.gcd_dvd_left m k) _
  have hd_k : Nat.gcd m k ∣ (n + totalResets (k := k) ms) * k :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_right m k) _
  rw [← hlin] at hd_k
  exact (Nat.dvd_add_right hd_m).mp hd_k

/-- If the $(n, m, k)$ hypercup problem is solvable and $1 \le k$, then $\gcd(m, k) \mid n$. -/
theorem gcd_dvd_of_isSolvable {n m k : ℕ} (hk : 1 ≤ k) (h : IsSolvable n m k) :
    Nat.gcd m k ∣ n := by
  obtain ⟨ms, hms⟩ := (isSolvable_def n m k).mp h
  exact gcd_dvd_of_solves hk hms

/-! ### Per-cup reset accounting and necessity of divisibility and reset conditions -/

/-- Number of times hypercup `c` resets from state `k - 1` back to `0` across move sequence `ms`
from state `0`, given by `cupRotations ms c / k`. -/
def cupResets {n : ℕ} (k : ℕ) (ms : List (Finset (Fin n))) (c : Fin n) : ℕ :=
  cupRotations ms c / k

/-- Definitional unfolding of `cupResets`. -/
theorem cupResets_def {n : ℕ} (k : ℕ) (ms : List (Finset (Fin n))) (c : Fin n) :
    cupResets k ms c = cupRotations ms c / k :=
  rfl

@[simp, grind =]
theorem cupResets_nil {n : ℕ} (k : ℕ) (c : Fin n) :
    cupResets k ([] : List (Finset (Fin n))) c = 0 := by
  simp [cupResets]

/-- In any move sequence `ms` solving the $(n, m, k)$ hypercup problem with $1 \le k$, each
hypercup `c` is rotated $(k - 1) + k \cdot (\mathrm{cupResets}\; k\; ms\; c)$ times. -/
theorem cupRotations_eq_pred_add_mul_cupResets {n m k : ℕ} {ms : List (Finset (Fin n))}
    (hk : 1 ≤ k) (h : Solves n m k ms) (c : Fin n) :
    cupRotations ms c = (k - 1) + k * cupResets k ms c := by
  obtain ⟨_, hmod⟩ := (solves_iff_forall_cupRotations_mod hk ms).mp h
  have hdiv := Nat.div_add_mod (cupRotations ms c) k
  rw [hmod c, ← cupResets_def] at hdiv
  omega

/-- For $1 \le k$ and any solving move sequence `ms`, the sum of per-cup reset counts across all
$n$ hypercups equals `totalResets ms`. -/
theorem sum_cupResets_eq_totalResets {n m k : ℕ} {ms : List (Finset (Fin n))}
    (hk : 1 ≤ k) (h : Solves n m k ms) :
    ∑ c : Fin n, cupResets k ms c = totalResets (k := k) ms := by
  obtain ⟨hms, _⟩ := (solves_def n m k ms).mp h
  have hrot := sum_cupRotations hms
  rw [length_mul_eq_mul_pred_add_totalResets_mul hk h] at hrot
  have hsum : ∑ c : Fin n, cupRotations ms c =
      n * (k - 1) + (∑ c : Fin n, cupResets k ms c) * k := by
    calc
      ∑ c : Fin n, cupRotations ms c =
          ∑ c : Fin n, ((k - 1) + k * cupResets k ms c) :=
        Finset.sum_congr rfl fun c _ ↦ cupRotations_eq_pred_add_mul_cupResets hk h c
      _ = (∑ _c : Fin n, (k - 1)) + ∑ c : Fin n, k * cupResets k ms c :=
        Finset.sum_add_distrib
      _ = n * (k - 1) + k * ∑ c : Fin n, cupResets k ms c := by
        simp [Finset.mul_sum]
      _ = n * (k - 1) + (∑ c : Fin n, cupResets k ms c) * k := by ring
  rw [hsum] at hrot
  exact Nat.eq_of_mul_eq_mul_right hk (Nat.add_left_cancel hrot)

/-- In any solving move sequence `ms` with $1 \le k$, each hypercup resets at most `totalResets ms`
times. -/
theorem cupResets_le_totalResets {n m k : ℕ} {ms : List (Finset (Fin n))}
    (hk : 1 ≤ k) (h : Solves n m k ms) (c : Fin n) :
    cupResets k ms c ≤ totalResets (k := k) ms := by
  rw [← sum_cupResets_eq_totalResets hk h]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)

/-- For $1 \le n$, $1 \le k$, and any solving move sequence `ms`, some hypercup `c` resets at least
$\lceil (\mathrm{totalResets}\; ms) / n \rceil$ times. -/
theorem exists_nat_ceil_le_cupResets {n m k : ℕ} {ms : List (Finset (Fin n))}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (h : Solves n m k ms) :
    ∃ c : Fin n, ⌈(totalResets (k := k) ms : ℚ) / (n : ℚ)⌉₊ ≤ cupResets k ms c := by
  set j := totalResets (k := k) ms
  by_cases hj : j = 0
  · refine ⟨⟨0, hn⟩, ?_⟩
    rw [hj, Nat.cast_zero, nat_ceil_div_zero_left]
    exact Nat.zero_le _
  · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj
    by_contra hcontra
    push Not at hcontra
    have hpos_ceil : 0 < ⌈(j : ℚ) / (n : ℚ)⌉₊ := nat_ceil_div_pos hj_pos hn
    have hle : ∀ c ∈ (Finset.univ : Finset (Fin n)),
        cupResets k ms c ≤ ⌈(j : ℚ) / (n : ℚ)⌉₊ - 1 := by
      intro c _
      have hlt := hcontra c
      omega
    have hsum_le : j ≤ (⌈(j : ℚ) / (n : ℚ)⌉₊ - 1) * n := by
      calc
        j = ∑ c : Fin n, cupResets k ms c := (sum_cupResets_eq_totalResets hk h).symm
        _ ≤ ∑ _c : Fin n, (⌈(j : ℚ) / (n : ℚ)⌉₊ - 1) := Finset.sum_le_sum hle
        _ = n * (⌈(j : ℚ) / (n : ℚ)⌉₊ - 1) := by simp
        _ = (⌈(j : ℚ) / (n : ℚ)⌉₊ - 1) * n := Nat.mul_comm _ _
    have hlt_j := nat_ceil_div_sub_one_mul_lt hj_pos hn
    omega

/-- For $1 \le m \le n$ and $1 \le k$, if move sequence `ms` solves the $(n, m, k)$ hypercup
problem, then $j = \mathrm{totalResets}\; ms$ satisfies `DivisibilityCondition n m k j`,
`ResetCondition n m k j`, and $\mathrm{length}(ms) = (n(k - 1) + j k) / m$. -/
theorem divisibility_and_reset_of_solves {n m k : ℕ} {ms : List (Finset (Fin n))}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k) (h : Solves n m k ms) :
    DivisibilityCondition n m k (totalResets (k := k) ms) ∧
      ResetCondition n m k (totalResets (k := k) ms) ∧
      ms.length = (n * (k - 1) + totalResets (k := k) ms * k) / m := by
  set j := totalResets (k := k) ms
  have hmul : ms.length * m = n * (k - 1) + j * k :=
    length_mul_eq_mul_pred_add_totalResets_mul hk h
  have hdiv : DivisibilityCondition n m k j := by
    rw [divisibilityCondition_iff]
    exact ⟨ms.length, by rw [← hmul, Nat.mul_comm]⟩
  have hlen : ms.length = (n * (k - 1) + j * k) / m := by
    rw [← hmul, Nat.mul_div_cancel _ hm]
  have hres : ResetCondition n m k j := by
    rw [resetCondition_iff, ← hlen]
    have hn : 1 ≤ n := le_trans hm hmn
    obtain ⟨c, hc⟩ := exists_nat_ceil_le_cupResets hn hk h
    calc
      (k - 1) + k * ⌈(j : ℚ) / (n : ℚ)⌉₊ ≤ (k - 1) + k * cupResets k ms c :=
        Nat.add_le_add_left (Nat.mul_le_mul_left k hc) (k - 1)
      _ = cupRotations ms c := (cupRotations_eq_pred_add_mul_cupResets hk h c).symm
      _ ≤ ms.length := cupRotations_le_length ms c
  exact ⟨hdiv, hres, hlen⟩

/-- For $1 \le m \le n$ and $1 \le k$, if the $(n, m, k)$ hypercup problem is solvable in `r`
moves, then there exists $j \in \mathbb{N}$ satisfying `DivisibilityCondition n m k j`,
`ResetCondition n m k j`, and $r = (n(k - 1) + j k) / m$. -/
theorem exists_divisibility_and_reset_of_solvesIn {n m k r : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k) (hr : SolvesIn n m k r) :
    ∃ j : ℕ, DivisibilityCondition n m k j ∧ ResetCondition n m k j ∧
      r = (n * (k - 1) + j * k) / m := by
  obtain ⟨ms, rfl, hsol⟩ := (solvesIn_def n m k r).mp hr
  exact ⟨totalResets (k := k) ms, divisibility_and_reset_of_solves hm hmn hk hsol⟩

/-- The $(8, 6, 2)$ hypercup problem cannot be solved in $2$ moves: although $j_\sigma = 2$ yields
$(8(2 - 1) + 2 \cdot 2) / 6 = 2$, it violates the reset condition. -/
theorem not_solvesIn_8_6_2_2 : ¬ SolvesIn 8 6 2 2 := by
  intro h
  obtain ⟨j, hdiv, hres, heq⟩ :=
    exists_divisibility_and_reset_of_solvesIn (by omega) (by omega) (by omega) h
  rw [divisibilityCondition_iff] at hdiv
  have hmul : (8 * (2 - 1) + j * 2) / 6 * 6 = 8 * (2 - 1) + j * 2 := Nat.div_mul_cancel hdiv
  have hj : j = 2 := by omega
  subst hj
  exact divisibility_and_not_reset_8_6_2_2.2 hres

end Hypercup
