module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven E. Landsburg, "Some Integer Sequences Arising From Game Theory", arXiv:2607.17102v1 (2026),
https://arxiv.org/abs/2607.17102. Original paper copyright (c) 2026 Steven E. Landsburg, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_17102/README.md. -/

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2607_17102.Defs

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Data.Fintype.Powerset
import Papers.arxiv_2607_17102.ProtocolFormula
import Papers.arxiv_2607_17102.SimpleProtocols

/-!
# Hotelling Protocols and $u$-Numbers (`arXiv:2607.17102v1`, Section 8)

Formalization of Part Two, Section 8 ("The $u$-numbers") of Steven E. Landsburg,
*Some Integer Sequences Arising From Game Theory* (`arXiv:2607.17102v1`).

## Main declarations

- `Papers.«arxiv-2607.17102».HotellingTurn`: a single turn in a Hotelling protocol, specifying the
  subsets of Alice's $m$ strategy sets and Bob's $n$ strategy sets played at that turn, with at
  least one player making at least one move.
- `Papers.«arxiv-2607.17102».IsNoAdjacentIdle`: condition forbidding two consecutive turns in
  which Alice does not play or two consecutive turns in which Bob does not play.
- `Papers.«arxiv-2607.17102».IsHotellingProtocol`,
  `Papers.«arxiv-2607.17102».HotellingProtocol`: combinatorial Hotelling protocols in which
  Alice plays each of her $m$ strategy sets once, Bob plays each of his $n$ strategy sets once,
  and no player is idle on two consecutive turns.
- `Papers.«arxiv-2607.17102».uNum`: the combinatorial count $u(m, n)$ of Hotelling protocols.
- `Papers.«arxiv-2607.17102».hotellingProtocolEquiv`: explicit bijection decomposing
  `HotellingProtocol m n` into a simple `(i, j)`-protocol together with surjections assigning
  Alice's $m$ moves to the $i$ Alice occurrences and Bob's $n$ moves to the $j$ Bob occurrences.
- `Papers.«arxiv-2607.17102».uNum_eq_sum`: the exact summation formula
  $$u(m, n) = \sum_{i = 0}^{m} \sum_{j = 0}^{n} i!\, j!\, \genfrac{\{}{\}}{0pt}{}{m}{i}
    \genfrac{\{}{\}}{0pt}{}{n}{j} t(i, j).$$

## Source correspondence

All references point to `vercounts-arxiv.tex`:
- Introduction (`line 69`): `uNum_two_two` ($u(2, 2) = 51$).
- Part Two, setup (`lines 565–573`): `HotellingTurn`, `IsNoAdjacentIdle`, `IsHotellingProtocol`,
  `HotellingProtocol`.
- Section 8 (`lines 576–602`, eq. `(8.1)`): `uNum`, `hotellingProtocolEquiv`, `uNum_eq_sum`,
  `uNum_pos`.
- Section 8 table (`lines 615–630`): `uNum_zero_zero`, `uNum_one_one`, `uNum_two_one`,
  `uNum_one_two`, `uNum_two_two`, `uNum_three_one`, `uNum_three_three`.
-/

@[expose] public section

namespace Papers.arxiv_2607_17102

/-! ### Hotelling turns and player-swap symmetry -/

/-- A single turn in a Hotelling protocol where Alice has `m` strategy sets and Bob has `n`
strategy sets, recording which strategy sets each player plays at that turn, subject to at least
one player making at least one move. -/
@[ext]
structure HotellingTurn (m n : ℕ) : Type where
  /-- The subset of Alice's `m` strategy sets played at this turn. -/
  aliceMoves : Finset (Fin m)
  /-- The subset of Bob's `n` strategy sets played at this turn. -/
  bobMoves : Finset (Fin n)
  /-- At least one player makes at least one move at this turn. -/
  nonempty : aliceMoves.Nonempty ∨ bobMoves.Nonempty
  deriving DecidableEq

/-- Canonical finite enumeration of `HotellingTurn m n`. -/
instance instFintypeHotellingTurn (m n : ℕ) : Fintype (HotellingTurn m n) :=
  Fintype.ofEquiv
    { p : Finset (Fin m) × Finset (Fin n) // p.1.Nonempty ∨ p.2.Nonempty }
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun t ↦ ⟨(t.aliceMoves, t.bobMoves), t.nonempty⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Stage participation symbol associated to a `HotellingTurn`: `.AB` if both players move,
`.A` if only Alice moves, and `.B` if only Bob moves. -/
def HotellingTurn.toSymbol {m n : ℕ} (t : HotellingTurn m n) : ProtocolSymbol :=
  if t.aliceMoves.Nonempty then
    if t.bobMoves.Nonempty then .AB else .A
  else .B

/-- Unfolding equation for `HotellingTurn.toSymbol`. -/
theorem HotellingTurn.toSymbol_def {m n : ℕ} (t : HotellingTurn m n) :
    t.toSymbol = if t.aliceMoves.Nonempty then
      if t.bobMoves.Nonempty then .AB else .A
    else .B := rfl

@[simp] theorem HotellingTurn.hasA_toSymbol {m n : ℕ} (t : HotellingTurn m n) :
    t.toSymbol.hasA = true ↔ t.aliceMoves.Nonempty := by
  rw [HotellingTurn.toSymbol_def]
  split_ifs <;> simp_all

@[simp] theorem HotellingTurn.hasB_toSymbol {m n : ℕ} (t : HotellingTurn m n) :
    t.toSymbol.hasB = true ↔ t.bobMoves.Nonempty := by
  rw [HotellingTurn.toSymbol_def]
  rcases t.nonempty with hA | hB <;> split_ifs <;> simp_all

@[simp] theorem HotellingTurn.toSymbol_eq_A_iff {m n : ℕ} (t : HotellingTurn m n) :
    t.toSymbol = .A ↔ t.aliceMoves.Nonempty ∧ ¬t.bobMoves.Nonempty := by
  rw [HotellingTurn.toSymbol_def]
  split_ifs <;> simp_all

@[simp] theorem HotellingTurn.toSymbol_eq_B_iff {m n : ℕ} (t : HotellingTurn m n) :
    t.toSymbol = .B ↔ ¬t.aliceMoves.Nonempty ∧ t.bobMoves.Nonempty := by
  rw [HotellingTurn.toSymbol_def]
  rcases t.nonempty with hA | hB <;> split_ifs <;> simp_all

@[simp] theorem HotellingTurn.toSymbol_eq_AB_iff {m n : ℕ} (t : HotellingTurn m n) :
    t.toSymbol = .AB ↔ t.aliceMoves.Nonempty ∧ t.bobMoves.Nonempty := by
  rw [HotellingTurn.toSymbol_def]
  split_ifs <;> simp_all

/-- Player-swapping involution on `HotellingTurn`, exchanging Alice's and Bob's move sets. -/
def HotellingTurn.swap {m n : ℕ} (t : HotellingTurn m n) : HotellingTurn n m where
  aliceMoves := t.bobMoves
  bobMoves := t.aliceMoves
  nonempty := t.nonempty.symm

/-- Unfolding equation for `HotellingTurn.swap`. -/
theorem HotellingTurn.swap_def {m n : ℕ} (t : HotellingTurn m n) :
    t.swap = ⟨t.bobMoves, t.aliceMoves, t.nonempty.symm⟩ := rfl

@[simp] theorem HotellingTurn.swap_aliceMoves {m n : ℕ} (t : HotellingTurn m n) :
    t.swap.aliceMoves = t.bobMoves := rfl

@[simp] theorem HotellingTurn.swap_bobMoves {m n : ℕ} (t : HotellingTurn m n) :
    t.swap.bobMoves = t.aliceMoves := rfl

@[simp] theorem HotellingTurn.swap_swap {m n : ℕ} (t : HotellingTurn m n) :
    t.swap.swap = t := rfl

@[simp] theorem HotellingTurn.toSymbol_swap {m n : ℕ} (t : HotellingTurn m n) :
    t.swap.toSymbol = t.toSymbol.swap := by
  rw [HotellingTurn.toSymbol_def, HotellingTurn.toSymbol_def]
  rcases t.nonempty with hA | hB <;> split_ifs <;> simp_all

/-! ### Non-adjacent idle turns and Hotelling protocol predicate -/

/-- Predicate on sequences of `HotellingTurn`s forbidding two consecutive turns in which Alice
makes no move and forbidding two consecutive turns in which Bob makes no move. -/
def IsNoAdjacentIdle {m n : ℕ} : List (HotellingTurn m n) → Prop
  | [] | [_] => True
  | x :: y :: rest =>
    ¬(¬x.aliceMoves.Nonempty ∧ ¬y.aliceMoves.Nonempty) ∧
      ¬(¬x.bobMoves.Nonempty ∧ ¬y.bobMoves.Nonempty) ∧
      IsNoAdjacentIdle (y :: rest)

/-- Unfolding characterization of `IsNoAdjacentIdle`. -/
theorem IsNoAdjacentIdle_def {m n : ℕ} (l : List (HotellingTurn m n)) :
    IsNoAdjacentIdle l ↔
      match l with
      | [] | [_] => True
      | x :: y :: rest =>
        ¬(¬x.aliceMoves.Nonempty ∧ ¬y.aliceMoves.Nonempty) ∧
          ¬(¬x.bobMoves.Nonempty ∧ ¬y.bobMoves.Nonempty) ∧
          IsNoAdjacentIdle (y :: rest) := by
  cases l with | nil => rfl | cons _ rest => cases rest <;> rfl

@[simp] theorem isNoAdjacentIdle_nil {m n : ℕ} :
    IsNoAdjacentIdle ([] : List (HotellingTurn m n)) := trivial

@[simp] theorem isNoAdjacentIdle_singleton {m n : ℕ} (t : HotellingTurn m n) :
    IsNoAdjacentIdle [t] := trivial

@[simp] theorem isNoAdjacentIdle_cons_cons {m n : ℕ} (x y : HotellingTurn m n)
    (rest : List (HotellingTurn m n)) :
    IsNoAdjacentIdle (x :: y :: rest) ↔
      ¬(¬x.aliceMoves.Nonempty ∧ ¬y.aliceMoves.Nonempty) ∧
        ¬(¬x.bobMoves.Nonempty ∧ ¬y.bobMoves.Nonempty) ∧
        IsNoAdjacentIdle (y :: rest) := Iff.rfl

/-- Decidability of `IsNoAdjacentIdle`. -/
instance instDecidablePredIsNoAdjacentIdle (m n : ℕ) :
    DecidablePred (@IsNoAdjacentIdle m n)
  | [] | [_] => isTrue trivial
  | x :: y :: rest =>
    have := instDecidablePredIsNoAdjacentIdle m n (y :: rest)
    inferInstanceAs (Decidable
      (¬(¬x.aliceMoves.Nonempty ∧ ¬y.aliceMoves.Nonempty) ∧
        ¬(¬x.bobMoves.Nonempty ∧ ¬y.bobMoves.Nonempty) ∧
        IsNoAdjacentIdle (y :: rest)))

private lemma turn_pair_idle_iff_solo {m n : ℕ} (x y : HotellingTurn m n) :
    (¬(¬x.aliceMoves.Nonempty ∧ ¬y.aliceMoves.Nonempty) ∧
      ¬(¬x.bobMoves.Nonempty ∧ ¬y.bobMoves.Nonempty)) ↔
      (¬(x.toSymbol = .A ∧ y.toSymbol = .A) ∧
        ¬(x.toSymbol = .B ∧ y.toSymbol = .B)) := by
  simp only [HotellingTurn.toSymbol_eq_A_iff, HotellingTurn.toSymbol_eq_B_iff]
  rcases x.nonempty with hxA | hxB <;> rcases y.nonempty with hyA | hyB <;> tauto

/-- `IsNoAdjacentIdle l` holds if and only if the induced sequence of stage symbols
`l.map HotellingTurn.toSymbol` has no adjacent solo moves. -/
theorem isNoAdjacentIdle_iff_isNoAdjacentSolo {m n : ℕ} :
    ∀ l : List (HotellingTurn m n),
      IsNoAdjacentIdle l ↔ IsNoAdjacentSolo (l.map HotellingTurn.toSymbol)
  | [] | [_] => by simp
  | x :: y :: rest => by
    have ih := isNoAdjacentIdle_iff_isNoAdjacentSolo (y :: rest)
    simp only [isNoAdjacentIdle_cons_cons, ih, List.map_cons, isNoAdjacentSolo_cons_cons]
    rw [← and_assoc, turn_pair_idle_iff_solo, and_assoc]

/-- Predicate stating that `l` is a Hotelling protocol for Alice's `m` strategy sets and Bob's
`n` strategy sets: no player is idle on two consecutive turns, Alice plays each of her `m`
strategy sets at a unique turn, and Bob plays each of his `n` strategy sets at a unique turn. -/
def IsHotellingProtocol {m n : ℕ} (l : List (HotellingTurn m n)) : Prop :=
  IsNoAdjacentIdle l ∧
    (∀ x : Fin m, ∃! k : Fin l.length, x ∈ l[k].aliceMoves) ∧
    (∀ y : Fin n, ∃! k : Fin l.length, y ∈ l[k].bobMoves)

/-- Unfolding equation for `IsHotellingProtocol`. -/
theorem IsHotellingProtocol_def {m n : ℕ} (l : List (HotellingTurn m n)) :
    IsHotellingProtocol l =
      (IsNoAdjacentIdle l ∧
        (∀ x : Fin m, ∃! k : Fin l.length, x ∈ l[k].aliceMoves) ∧
        (∀ y : Fin n, ∃! k : Fin l.length, y ∈ l[k].bobMoves)) := rfl

/-- Characterization of `IsHotellingProtocol`. -/
@[simp] theorem isHotellingProtocol_iff {m n : ℕ} (l : List (HotellingTurn m n)) :
    IsHotellingProtocol l ↔
      IsNoAdjacentIdle l ∧
        (∀ x : Fin m, ∃! k : Fin l.length, x ∈ l[k].aliceMoves) ∧
        (∀ y : Fin n, ∃! k : Fin l.length, y ∈ l[k].bobMoves) := Iff.rfl

/-- Decidability of `IsHotellingProtocol`. -/
instance instDecidablePredIsHotellingProtocol (m n : ℕ) :
    DecidablePred (@IsHotellingProtocol m n) :=
  fun l ↦ by
    rw [IsHotellingProtocol_def]
    dsimp only [ExistsUnique]
    infer_instance

private lemma length_filter_eq_card_fin {α : Type*} :
    ∀ (xs : List α) (p : α → Bool),
      (xs.filter p).length = (Finset.univ.filter (fun k : Fin xs.length ↦ p xs[k])).card
  | [], _ => by simp
  | t :: ts, p => by
    rw [Finset.card_filter]
    have hsum : (∑ k : Fin (t :: ts).length, if p (t :: ts)[k] = true then 1 else 0) =
        (if p t = true then 1 else 0) +
          ∑ k : Fin ts.length, if p ts[k] = true then 1 else 0 :=
      Fin.sum_univ_succ (fun k : Fin (ts.length + 1) ↦
        if p (t :: ts)[k] = true then 1 else 0)
    rw [hsum, ← Finset.card_filter, ← length_filter_eq_card_fin ts p, List.filter_cons]
    split_ifs <;> simp [Nat.add_comm]

private lemma countA_map_toSymbol_le {m n : ℕ} (l : List (HotellingTurn m n))
    (hA : ∀ x : Fin m, ∃! k : Fin l.length, x ∈ l[k].aliceMoves) :
    countA (l.map HotellingTurn.toSymbol) ≤ m := by
  let f : Fin m → Fin l.length := fun x ↦ (hA x).choose
  have hsub : Finset.univ.filter (fun k : Fin l.length ↦ l[k].aliceMoves.Nonempty) ⊆
      Finset.univ.image f := by
    intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨x, hx⟩ := hk.2
    rw [Finset.mem_image]
    exact ⟨x, Finset.mem_univ x, ((hA x).choose_spec.2 k hx).symm⟩
  have hcount : countA (l.map HotellingTurn.toSymbol) =
      (Finset.univ.filter (fun k : Fin l.length ↦ l[k].aliceMoves.Nonempty)).card := by
    rw [countA_def, List.countP_map, List.countP_eq_length_filter, length_filter_eq_card_fin]
    congr 1
    ext k
    simp
  rw [hcount]
  calc
    (Finset.univ.filter (fun k : Fin l.length ↦ l[k].aliceMoves.Nonempty)).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
    _ = m := Finset.card_fin m

private lemma countA_map_swap_toSymbol {m n : ℕ} :
    ∀ xs : List (HotellingTurn m n),
      countA ((xs.map HotellingTurn.swap).map HotellingTurn.toSymbol) =
        countB (xs.map HotellingTurn.toSymbol)
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons, countA_cons, countB_cons, HotellingTurn.toSymbol_swap,
      ProtocolSymbol.hasA_swap, countA_map_swap_toSymbol ts]

private lemma countB_map_toSymbol_le {m n : ℕ} (l : List (HotellingTurn m n))
    (hB : ∀ y : Fin n, ∃! k : Fin l.length, y ∈ l[k].bobMoves) :
    countB (l.map HotellingTurn.toSymbol) ≤ n := by
  have hlen : (l.map HotellingTurn.swap).length = l.length :=
    List.length_map (f := HotellingTurn.swap)
  have hswapA : ∀ y : Fin n, ∃! k : Fin (l.map HotellingTurn.swap).length,
      y ∈ (l.map HotellingTurn.swap)[k].aliceMoves := by
    intro y
    obtain ⟨k, hk, huniq⟩ := hB y
    let k' : Fin (l.map HotellingTurn.swap).length := ⟨k.1, hlen.symm ▸ k.2⟩
    refine ⟨k', ?_, ?_⟩
    · simpa [k'] using hk
    · intro j hj
      let j' : Fin l.length := ⟨j.1, hlen ▸ j.2⟩
      have hj' : y ∈ l[j'].bobMoves := by simpa [j'] using hj
      have hj_eq : j' = k := huniq j' hj'
      have hval : j'.1 = k.1 := congrArg (fun z : Fin l.length ↦ z.1) hj_eq
      exact Fin.ext hval
  have hle := countA_map_toSymbol_le (l.map HotellingTurn.swap) hswapA
  rw [countA_map_swap_toSymbol] at hle
  exact hle

/-- Every Hotelling protocol for `(m, n)` strategy sets has length at most `m + n`. -/
theorem IsHotellingProtocol.length_le {m n : ℕ} {l : List (HotellingTurn m n)}
    (hl : IsHotellingProtocol l) : l.length ≤ m + n := by
  have hlen := length_le_countA_add_countB (l.map HotellingTurn.toSymbol)
  rw [List.length_map] at hlen
  have hA := countA_map_toSymbol_le l hl.2.1
  have hB := countB_map_toSymbol_le l hl.2.2
  omega

/-! ### The type of Hotelling protocols and $u$-numbers -/

/-- Type of Hotelling protocols for Alice's `m` strategy sets and Bob's `n` strategy sets. -/
def HotellingProtocol (m n : ℕ) : Type :=
  { l : List (HotellingTurn m n) // IsHotellingProtocol l }

/-- Unfolding equation for `HotellingProtocol`. -/
theorem HotellingProtocol_def (m n : ℕ) :
    HotellingProtocol m n = { l : List (HotellingTurn m n) // IsHotellingProtocol l } := rfl

/-- Decidable equality on `HotellingProtocol m n`. -/
instance instDecidableEqHotellingProtocol (m n : ℕ) : DecidableEq (HotellingProtocol m n) :=
  fun x y ↦ decidable_of_iff (x.1 = y.1) Subtype.ext_iff.symm

/-- Every `HotellingProtocol m n` has length at most `m + n`. -/
theorem HotellingProtocol.length_le {m n : ℕ} (p : HotellingProtocol m n) :
    p.1.length ≤ m + n := p.2.length_le

/-- Canonical `Fintype` instance on `HotellingProtocol m n`. -/
instance instFintypeHotellingProtocol (m n : ℕ) : Fintype (HotellingProtocol m n) :=
  Fintype.ofEquiv
    { f : (k : Fin (m + n + 1)) × (Fin k.1 → HotellingTurn m n) //
        IsHotellingProtocol (List.ofFn f.2) }
    { toFun := fun x ↦ ⟨List.ofFn x.1.2, x.2⟩
      invFun := fun p ↦ ⟨⟨⟨p.1.length, Nat.lt_succ_of_le p.length_le⟩, fun k ↦ p.1[k]⟩, by
        have hof : (List.ofFn fun k : Fin p.1.length ↦ p.1[k]) = p.1 := List.ofFn_getElem
        exact hof.symm ▸ p.2⟩
      left_inv := fun ⟨⟨⟨k, _⟩, g⟩, _⟩ ↦ by
        apply Subtype.ext; dsimp only
        have hlen : (List.ofFn g).length = k := List.length_ofFn
        refine Sigma.ext (Fin.ext hlen) ?_
        rw [Fin.heq_fun_iff hlen]; intro j; simp
      right_inv := fun p ↦ Subtype.ext List.ofFn_getElem }

private lemma isHotellingProtocol_map_swap {m n : ℕ} {l : List (HotellingTurn m n)}
    (hl : IsHotellingProtocol l) : IsHotellingProtocol (l.map HotellingTurn.swap) := by
  have hlen : (l.map HotellingTurn.swap).length = l.length :=
    List.length_map (f := HotellingTurn.swap)
  refine ⟨?_, ?_, ?_⟩
  · rw [isNoAdjacentIdle_iff_isNoAdjacentSolo]
    have hmap : (l.map HotellingTurn.swap).map HotellingTurn.toSymbol =
        (l.map HotellingTurn.toSymbol).map ProtocolSymbol.swap := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    have hsolo : IsNoAdjacentSolo (l.map HotellingTurn.toSymbol) :=
      (isNoAdjacentIdle_iff_isNoAdjacentSolo l).mp hl.1
    have hswap : ∀ w : List ProtocolSymbol,
        IsNoAdjacentSolo w → IsNoAdjacentSolo (w.map ProtocolSymbol.swap) := by
      intro w
      induction w with
      | nil => intro; simp
      | cons a rest ih =>
        cases rest with
        | nil => intro; simp
        | cons b tail =>
          intro h
          simp only [List.map_cons, isNoAdjacentSolo_cons_cons] at h ⊢
          refine ⟨?_, ?_, ih h.2.2⟩
          · intro ⟨ha, hb⟩; exact h.2.1 ⟨by cases a <;> simp_all, by cases b <;> simp_all⟩
          · intro ⟨ha, hb⟩; exact h.1 ⟨by cases a <;> simp_all, by cases b <;> simp_all⟩
    exact hswap _ hsolo
  · intro y
    obtain ⟨k, hk, huniq⟩ := hl.2.2 y
    let k' : Fin (l.map HotellingTurn.swap).length := ⟨k.1, hlen.symm ▸ k.2⟩
    refine ⟨k', by simpa [k'] using hk, ?_⟩
    intro j hj
    let j' : Fin l.length := ⟨j.1, hlen ▸ j.2⟩
    have hj' : y ∈ l[j'].bobMoves := by simpa [j'] using hj
    have hj_eq : j' = k := huniq j' hj'
    have hval : j'.1 = k.1 := congrArg (fun z : Fin l.length ↦ z.1) hj_eq
    exact Fin.ext hval
  · intro x
    obtain ⟨k, hk, huniq⟩ := hl.2.1 x
    let k' : Fin (l.map HotellingTurn.swap).length := ⟨k.1, hlen.symm ▸ k.2⟩
    refine ⟨k', by simpa [k'] using hk, ?_⟩
    intro j hj
    let j' : Fin l.length := ⟨j.1, hlen ▸ j.2⟩
    have hj' : x ∈ l[j'].aliceMoves := by simpa [j'] using hj
    have hj_eq : j' = k := huniq j' hj'
    have hval : j'.1 = k.1 := congrArg (fun z : Fin l.length ↦ z.1) hj_eq
    exact Fin.ext hval

/-- Player-swapping equivalence between `HotellingProtocol m n` and `HotellingProtocol n m`. -/
def HotellingProtocol.swapEquiv (m n : ℕ) : HotellingProtocol m n ≃ HotellingProtocol n m where
  toFun p := ⟨p.1.map HotellingTurn.swap, by exact isHotellingProtocol_map_swap p.2⟩
  invFun p := ⟨p.1.map HotellingTurn.swap, by exact isHotellingProtocol_map_swap p.2⟩
  left_inv p := Subtype.ext <| by simp [List.map_map, Function.comp_def]
  right_inv p := Subtype.ext <| by simp [List.map_map, Function.comp_def]

@[simp] theorem HotellingProtocol.swapEquiv_apply_val {m n : ℕ} (p : HotellingProtocol m n) :
    (HotellingProtocol.swapEquiv m n p).1 = p.1.map HotellingTurn.swap := rfl

@[simp] theorem HotellingProtocol.swapEquiv_symm (m n : ℕ) :
    (HotellingProtocol.swapEquiv m n).symm = HotellingProtocol.swapEquiv n m := rfl

/-- The $u$-number $u(m, n)$, defined combinatorially as the number of Hotelling protocols when
Alice has `m` strategy sets and Bob has `n` strategy sets. -/
def uNum (m n : ℕ) : ℕ := Fintype.card (HotellingProtocol m n)

/-- Unfolding equation for `uNum`. -/
theorem uNum_def (m n : ℕ) : uNum m n = Fintype.card (HotellingProtocol m n) := rfl

/-- Symmetry of the $u$-numbers: $u(m, n) = u(n, m)$. -/
theorem uNum_comm (m n : ℕ) : uNum m n = uNum n m :=
  Fintype.card_congr (HotellingProtocol.swapEquiv m n)

end Papers.arxiv_2607_17102

end

public section

namespace Papers.arxiv_2607_17102

/-! ### Explicit bijection and Equation (8.1) -/

private noncomputable def truePosEquiv {α : Type*} (p : α → Bool) :
    ∀ (w : List α), { k : Fin w.length // p w[k] = true } ≃ Fin (w.countP p)
  | [] =>
    { toFun := fun k ↦ Fin.elim0 k.1
      invFun := fun r ↦ Fin.elim0 r
      left_inv := fun k ↦ Fin.elim0 k.1
      right_inv := fun r ↦ Fin.elim0 r }
  | a :: rest => by
    by_cases hp : p a = true
    · have hcount : (a :: rest).countP p = rest.countP p + 1 := by simp [hp]
      refine (Equiv.ofBijective ?_ ?_).trans (finCongr hcount.symm)
      · rintro ⟨k, hk⟩
        revert hk
        refine Fin.cases (fun _ ↦ 0) (fun k' hk ↦ ?_) k
        have hk' : p rest[k'] = true := by simp only [Fin.getElem_fin] at hk; exact hk
        exact (truePosEquiv p rest ⟨k', hk'⟩).succ
      · constructor
        · rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ h
          revert hk₁ hk₂
          refine Fin.cases ?_ (fun k₁' ↦ ?_) k₁
          · refine Fin.cases (fun _ _ _ ↦ rfl) (fun k₂' _ _ h ↦ ?_) k₂
            exact absurd h.symm (Fin.succ_ne_zero _)
          · refine Fin.cases (fun _ _ h ↦ ?_) (fun k₂' _ _ h ↦ ?_) k₂
            · exact absurd h (Fin.succ_ne_zero _)
            · simp only [Fin.cases_succ, Fin.succ_inj] at h
              have heq := (truePosEquiv p rest).injective h
              exact Subtype.ext (congrArg Fin.succ (congrArg Subtype.val heq))
        · intro r
          cases r using Fin.cases with
          | zero => exact ⟨⟨0, by simpa using hp⟩, rfl⟩
          | succ r' =>
            obtain ⟨⟨k', hk'⟩, hkr⟩ := (truePosEquiv p rest).surjective r'
            exact ⟨⟨k'.succ, by simpa using hk'⟩, by simp only [Fin.cases_succ, hkr]⟩
    · have hp' : p a = false := Bool.eq_false_iff.mpr hp
      have hcount : (a :: rest).countP p = rest.countP p := by simp [hp']
      refine (Equiv.ofBijective ?_ ?_).trans (finCongr hcount.symm)
      · rintro ⟨k, hk⟩
        revert hk
        refine Fin.cases (fun hk ↦ ?_) (fun k' hk ↦ ?_) k
        · exfalso; simp [hp'] at hk
        · have hk' : p rest[k'] = true := by simp only [Fin.getElem_fin] at hk; exact hk
          exact truePosEquiv p rest ⟨k', hk'⟩
      · constructor
        · rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ h
          revert hk₁ hk₂
          refine Fin.cases (fun hk₁ ↦ ?_) (fun k₁' hk₁ ↦ ?_) k₁
          · exfalso; simp [hp'] at hk₁
          · refine Fin.cases (fun hk₂ _ ↦ ?_) (fun k₂' hk₂ h ↦ ?_) k₂
            · exfalso; simp [hp'] at hk₂
            · simp only [Fin.cases_succ] at h
              have heq := (truePosEquiv p rest).injective h
              exact Subtype.ext (congrArg Fin.succ (congrArg Subtype.val heq))
        · intro r
          obtain ⟨⟨k', hk'⟩, hkr⟩ := (truePosEquiv p rest).surjective r
          exact ⟨⟨k'.succ, by simpa using hk'⟩, by simp only [Fin.cases_succ, hkr]⟩

private lemma truePosEquiv_val_heq {α : Type*} (p : α → Bool) {w₁ w₂ : List α} (hw : w₁ = w₂)
    (k₁ : { k : Fin w₁.length // p w₁[k] = true })
    (k₂ : { k : Fin w₂.length // p w₂[k] = true }) (hk : k₁.1.1 = k₂.1.1) :
    (truePosEquiv p w₁ k₁).1 = (truePosEquiv p w₂ k₂).1 := by
  subst hw
  have hsub : k₁ = k₂ := Subtype.ext (Fin.ext hk)
  subst hsub
  rfl

private def firstIdxIn {α : Type*} (P : α → Bool) : List α → ℕ
  | [] => 0
  | a :: rest => if P a then 0 else firstIdxIn P rest + 1

private lemma firstIdxIn_lt {α : Type*} (P : α → Bool) :
    ∀ {l : List α}, (∃ k : Fin l.length, P l[k] = true) → firstIdxIn P l < l.length
  | [], ⟨k, _⟩ => Fin.elim0 k
  | a :: rest, ⟨k, hk⟩ => by
    simp only [firstIdxIn, List.length_cons]
    split_ifs with ha
    · exact Nat.zero_lt_succ _
    · have hex : ∃ k' : Fin rest.length, P rest[k'] = true := by
        cases k using Fin.cases with
        | zero => simp [ha] at hk
        | succ k' => exact ⟨k', by simpa using hk⟩
      exact Nat.succ_lt_succ (firstIdxIn_lt P hex)

private lemma firstIdxIn_spec {α : Type*} (P : α → Bool) :
    ∀ {l : List α} (h : ∃ k : Fin l.length, P l[k] = true),
      P (l[firstIdxIn P l]'(firstIdxIn_lt P h)) = true
  | [], ⟨k, _⟩ => Fin.elim0 k
  | a :: rest, ⟨k, hk⟩ => by
    simp only [firstIdxIn]
    split_ifs with ha
    · simpa using ha
    · have hex : ∃ k' : Fin rest.length, P rest[k'] = true := by
        cases k using Fin.cases with
        | zero => simp [ha] at hk
        | succ k' => exact ⟨k', by simpa using hk⟩
      simpa using firstIdxIn_spec P hex

private noncomputable def fiberAt {m : ℕ} {α β : Type*} [DecidableEq α] (P : β → Bool) (w : List β)
    (e : { k : Fin w.length // P w[k] = true } ≃ α) (f : Fin m → α) (k : Fin w.length) :
    Finset (Fin m) :=
  if hk : P w[k] = true then
    Finset.univ.filter (fun x : Fin m ↦ f x = e ⟨k, hk⟩)
  else ∅

private lemma mem_fiberAt_iff {m : ℕ} {α β : Type*} [DecidableEq α] (P : β → Bool) (w : List β)
    (e : { k : Fin w.length // P w[k] = true } ≃ α) (f : Fin m → α) (k : Fin w.length)
    (x : Fin m) :
    x ∈ fiberAt P w e f k ↔ ∃ hk : P w[k] = true, f x = e ⟨k, hk⟩ := by
  simp only [fiberAt]
  split_ifs with hk
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hfx ↦ ⟨hk, hfx⟩, fun ⟨_, hfx⟩ ↦ hfx⟩
  · simp only [Finset.notMem_empty, false_iff, not_exists]
    intro h
    exact absurd h hk

private lemma simple_sigma_ext {m n : ℕ}
    {a₁ a₂ : Fin (m + 1)} {b₁ b₂ : Fin (n + 1)}
    {c₁ : SimpleProtocol a₁.1 b₁.1 ×
      { f : Fin m → Fin a₁.1 // Function.Surjective f } ×
      { g : Fin n → Fin b₁.1 // Function.Surjective g }}
    {c₂ : SimpleProtocol a₂.1 b₂.1 ×
      { f : Fin m → Fin a₂.1 // Function.Surjective f } ×
      { g : Fin n → Fin b₂.1 // Function.Surjective g }}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : HEq c₁ c₂) :
    (⟨a₁, b₁, c₁⟩ : Σ (i : Fin (m + 1)) (j : Fin (n + 1)),
      SimpleProtocol i.1 j.1 ×
        { f : Fin m → Fin i.1 // Function.Surjective f } ×
        { g : Fin n → Fin j.1 // Function.Surjective g }) = ⟨a₂, b₂, c₂⟩ := by
  subst ha; subst hb; subst hc; rfl

private lemma simple_triple_heq {m n i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ = i₂) (hj : j₁ = j₂)
    {s₁ : SimpleProtocol i₁ j₁} {s₂ : SimpleProtocol i₂ j₂}
    {f₁ : { f : Fin m → Fin i₁ // Function.Surjective f }}
    {f₂ : { f : Fin m → Fin i₂ // Function.Surjective f }}
    {g₁ : { g : Fin n → Fin j₁ // Function.Surjective g }}
    {g₂ : { g : Fin n → Fin j₂ // Function.Surjective g }}
    (hs : s₁.1 = s₂.1)
    (hf : ∀ x : Fin m, (f₁.1 x).1 = (f₂.1 x).1)
    (hg : ∀ y : Fin n, (g₁.1 y).1 = (g₂.1 y).1) :
    HEq (s₁, f₁, g₁) (s₂, f₂, g₂) := by
  subst hi; subst hj
  rw [heq_iff_eq]
  refine Prod.ext (Subtype.ext hs) (Prod.ext ?_ ?_)
  · exact Subtype.ext (funext fun x ↦ Fin.ext (hf x))
  · exact Subtype.ext (funext fun y ↦ Fin.ext (hg y))

private noncomputable def toHotellingData {m n : ℕ} (p : HotellingProtocol m n) :
    Σ (i : Fin (m + 1)) (j : Fin (n + 1)),
      SimpleProtocol i.1 j.1 ×
        { f : Fin m → Fin i.1 // Function.Surjective f } ×
        { g : Fin n → Fin j.1 // Function.Surjective g } :=
  let w := p.1.map HotellingTurn.toSymbol
  have hw_len : w.length = p.1.length := List.length_map (f := HotellingTurn.toSymbol)
  let i : Fin (m + 1) :=
    ⟨countA w, by exact Nat.lt_succ_of_le (countA_map_toSymbol_le p.1 p.2.2.1)⟩
  let j : Fin (n + 1) :=
    ⟨countB w, by exact Nat.lt_succ_of_le (countB_map_toSymbol_le p.1 p.2.2.2)⟩
  have hsimple : IsSimpleProtocol i.1 j.1 w := by
    exact ⟨(isNoAdjacentIdle_iff_isNoAdjacentSolo p.1).mp p.2.1, rfl, rfl⟩
  let eA : { k : Fin w.length // w[k].hasA = true } ≃ Fin i.1 :=
    truePosEquiv ProtocolSymbol.hasA w
  let eB : { k : Fin w.length // w[k].hasB = true } ≃ Fin j.1 :=
    truePosEquiv ProtocolSymbol.hasB w
  let predA (x : Fin m) (t : HotellingTurn m n) : Bool := decide (x ∈ t.aliceMoves)
  have hexA (x : Fin m) : ∃ k : Fin p.1.length, predA x p.1[k] = true := by
    obtain ⟨k, hk, _⟩ := p.2.2.1 x; exact ⟨k, decide_eq_true hk⟩
  let turnA (x : Fin m) : Fin p.1.length :=
    ⟨firstIdxIn (predA x) p.1, by exact firstIdxIn_lt (predA x) (hexA x)⟩
  have hturnA_mem (x : Fin m) : x ∈ p.1[turnA x].aliceMoves := by
    exact of_decide_eq_true (firstIdxIn_spec (predA x) (hexA x))
  let idxA (x : Fin m) : Fin w.length := ⟨(turnA x).1, hw_len.symm ▸ (turnA x).2⟩
  have hturnA_hasA (x : Fin m) : w[idxA x].hasA = true := by
    simp only [w, idxA, Fin.getElem_fin, List.getElem_map, HotellingTurn.hasA_toSymbol]
    exact ⟨x, by simpa [turnA] using hturnA_mem x⟩
  let f : Fin m → Fin i.1 := fun x ↦ eA ⟨idxA x, hturnA_hasA x⟩
  have hf_surj : Function.Surjective f := by
    intro r; obtain ⟨⟨k, hkA⟩, hkr⟩ := eA.surjective r
    let k' : Fin p.1.length := ⟨k.1, hw_len ▸ k.2⟩
    obtain ⟨x, hx⟩ : p.1[k'].aliceMoves.Nonempty := by
      simpa [w, k', HotellingTurn.hasA_toSymbol] using hkA
    refine ⟨x, ?_⟩
    have hk_eq : (turnA x).1 = k.1 :=
      congrArg Fin.val (((p.2.2.1 x).choose_spec.2 (turnA x) (hturnA_mem x)).trans
        ((p.2.2.1 x).choose_spec.2 k' hx).symm)
    have hsub : (⟨idxA x, hturnA_hasA x⟩ : { k : Fin w.length // w[k].hasA = true }) =
        ⟨k, hkA⟩ := Subtype.ext (Fin.ext hk_eq)
    simpa [f, hsub] using hkr
  let predB (y : Fin n) (t : HotellingTurn m n) : Bool := decide (y ∈ t.bobMoves)
  have hexB (y : Fin n) : ∃ k : Fin p.1.length, predB y p.1[k] = true := by
    obtain ⟨k, hk, _⟩ := p.2.2.2 y; exact ⟨k, decide_eq_true hk⟩
  let turnB (y : Fin n) : Fin p.1.length :=
    ⟨firstIdxIn (predB y) p.1, by exact firstIdxIn_lt (predB y) (hexB y)⟩
  have hturnB_mem (y : Fin n) : y ∈ p.1[turnB y].bobMoves := by
    exact of_decide_eq_true (firstIdxIn_spec (predB y) (hexB y))
  let idxB (y : Fin n) : Fin w.length := ⟨(turnB y).1, hw_len.symm ▸ (turnB y).2⟩
  have hturnB_hasB (y : Fin n) : w[idxB y].hasB = true := by
    simp only [w, idxB, Fin.getElem_fin, List.getElem_map, HotellingTurn.hasB_toSymbol]
    exact ⟨y, by simpa [turnB] using hturnB_mem y⟩
  let g : Fin n → Fin j.1 := fun y ↦ eB ⟨idxB y, hturnB_hasB y⟩
  have hg_surj : Function.Surjective g := by
    intro r; obtain ⟨⟨k, hkB⟩, hkr⟩ := eB.surjective r
    let k' : Fin p.1.length := ⟨k.1, hw_len ▸ k.2⟩
    obtain ⟨y, hy⟩ : p.1[k'].bobMoves.Nonempty := by
      simpa [w, k', HotellingTurn.hasB_toSymbol] using hkB
    refine ⟨y, ?_⟩
    have hk_eq : (turnB y).1 = k.1 :=
      congrArg Fin.val (((p.2.2.2 y).choose_spec.2 (turnB y) (hturnB_mem y)).trans
        ((p.2.2.2 y).choose_spec.2 k' hy).symm)
    have hsub : (⟨idxB y, hturnB_hasB y⟩ : { k : Fin w.length // w[k].hasB = true }) =
        ⟨k, hkB⟩ := Subtype.ext (Fin.ext hk_eq)
    simpa [g, hsub] using hkr
  ⟨i, j, ⟨w, hsimple⟩, ⟨f, hf_surj⟩, ⟨g, hg_surj⟩⟩

private noncomputable def ofHotellingData {m n : ℕ}
    (d : Σ (i : Fin (m + 1)) (j : Fin (n + 1)),
      SimpleProtocol i.1 j.1 ×
        { f : Fin m → Fin i.1 // Function.Surjective f } ×
        { g : Fin n → Fin j.1 // Function.Surjective g }) : HotellingProtocol m n :=
  let i := d.1
  let j := d.2.1
  let w := d.2.2.1.1
  have hadj : IsNoAdjacentSolo w := d.2.2.1.2.1
  have hA' : w.countP ProtocolSymbol.hasA = i.1 := d.2.2.1.2.2.1
  have hB' : w.countP ProtocolSymbol.hasB = j.1 := d.2.2.1.2.2.2
  let f := d.2.2.2.1.1
  have hf : Function.Surjective f := d.2.2.2.1.2
  let g := d.2.2.2.2.1
  have hg : Function.Surjective g := d.2.2.2.2.2
  let eA : { k : Fin w.length // w[k].hasA = true } ≃ Fin i.1 :=
    (truePosEquiv ProtocolSymbol.hasA w).trans (finCongr hA')
  let eB : { k : Fin w.length // w[k].hasB = true } ≃ Fin j.1 :=
    (truePosEquiv ProtocolSymbol.hasB w).trans (finCongr hB')
  have hnonempty (k : Fin w.length) :
      (fiberAt ProtocolSymbol.hasA w eA f k).Nonempty ∨
        (fiberAt ProtocolSymbol.hasB w eB g k).Nonempty := by
    rcases hs : w[k] with _ | _ | _
    · left; have hkA : w[k].hasA = true := by simp [hs]
      obtain ⟨x, hx⟩ := hf (eA ⟨k, hkA⟩)
      exact ⟨x, by exact (mem_fiberAt_iff _ _ _ _ _ _).mpr ⟨hkA, hx⟩⟩
    · right; have hkB : w[k].hasB = true := by simp [hs]
      obtain ⟨y, hy⟩ := hg (eB ⟨k, hkB⟩)
      exact ⟨y, by exact (mem_fiberAt_iff _ _ _ _ _ _).mpr ⟨hkB, hy⟩⟩
    · left; have hkA : w[k].hasA = true := by simp [hs]
      obtain ⟨x, hx⟩ := hf (eA ⟨k, hkA⟩)
      exact ⟨x, by exact (mem_fiberAt_iff _ _ _ _ _ _).mpr ⟨hkA, hx⟩⟩
  let turnAt (k : Fin w.length) : HotellingTurn m n :=
    ⟨fiberAt ProtocolSymbol.hasA w eA f k, fiberAt ProtocolSymbol.hasB w eB g k, hnonempty k⟩
  let l : List (HotellingTurn m n) := List.ofFn turnAt
  have hlen : l.length = w.length := List.length_ofFn
  have hsym (k : Fin w.length) : (turnAt k).toSymbol = w[k] := by
    rcases hs : w[k] with _ | _ | _
    · have hkA : w[k].hasA = true := by simp [hs]
      have hkB : ¬w[k].hasB = true := by simp [hs]
      obtain ⟨x, hx⟩ := hf (eA ⟨k, hkA⟩)
      rw [HotellingTurn.toSymbol_eq_A_iff]
      refine ⟨⟨x, by exact (mem_fiberAt_iff _ _ _ _ _ _).mpr ⟨hkA, hx⟩⟩, ?_⟩
      rintro ⟨y, hy⟩
      have hB'' : w[k].hasB = true := by
        obtain ⟨h, _⟩ := (mem_fiberAt_iff _ _ _ _ _ _).mp hy; exact h
      exact hkB hB''
    · have hkA : ¬w[k].hasA = true := by simp [hs]
      have hkB : w[k].hasB = true := by simp [hs]
      obtain ⟨y, hy⟩ := hg (eB ⟨k, hkB⟩)
      rw [HotellingTurn.toSymbol_eq_B_iff]
      refine ⟨?_, ⟨y, by exact (mem_fiberAt_iff _ _ _ _ _ _).mpr ⟨hkB, hy⟩⟩⟩
      rintro ⟨x, hx⟩
      have hA'' : w[k].hasA = true := by
        obtain ⟨h, _⟩ := (mem_fiberAt_iff _ _ _ _ _ _).mp hx; exact h
      exact hkA hA''
    · have hkA : w[k].hasA = true := by simp [hs]
      have hkB : w[k].hasB = true := by simp [hs]
      obtain ⟨x, hx⟩ := hf (eA ⟨k, hkA⟩)
      obtain ⟨y, hy⟩ := hg (eB ⟨k, hkB⟩)
      rw [HotellingTurn.toSymbol_eq_AB_iff]
      exact ⟨⟨x, by exact (mem_fiberAt_iff _ _ _ _ _ _).mpr ⟨hkA, hx⟩⟩,
        ⟨y, by exact (mem_fiberAt_iff _ _ _ _ _ _).mpr ⟨hkB, hy⟩⟩⟩
  have hmap : l.map HotellingTurn.toSymbol = w := by
    apply List.ext_getElem
    · simp [hlen]
    · intro idx _ h2
      simp only [l, List.getElem_map, List.getElem_ofFn]; exact hsym ⟨idx, h2⟩
  ⟨l, by
    refine ⟨?_, ?_, ?_⟩
    · rw [isNoAdjacentIdle_iff_isNoAdjacentSolo, hmap]; exact hadj
    · intro x
      obtain ⟨⟨k₀, hk₀A⟩, hkr⟩ := eA.surjective (f x)
      let k₀' : Fin l.length := ⟨k₀.1, hlen.symm ▸ k₀.2⟩
      refine ⟨k₀', ?_, ?_⟩
      · simp only [l, k₀', Fin.getElem_fin, List.getElem_ofFn, turnAt]
        exact (mem_fiberAt_iff _ _ _ _ _ _).mpr ⟨hk₀A, hkr.symm⟩
      · intro k hk
        simp only [l, Fin.getElem_fin, List.getElem_ofFn, turnAt] at hk
        obtain ⟨hkA, hfk⟩ := (mem_fiberAt_iff _ _ _ _ _ _).mp hk
        have heq := eA.injective (hkr.trans hfk)
        exact Fin.ext (congrArg Fin.val (congrArg Subtype.val heq)).symm
    · intro y
      obtain ⟨⟨k₀, hk₀B⟩, hkr⟩ := eB.surjective (g y)
      let k₀' : Fin l.length := ⟨k₀.1, hlen.symm ▸ k₀.2⟩
      refine ⟨k₀', ?_, ?_⟩
      · simp only [l, k₀', Fin.getElem_fin, List.getElem_ofFn, turnAt]
        exact (mem_fiberAt_iff _ _ _ _ _ _).mpr ⟨hk₀B, hkr.symm⟩
      · intro k hk
        simp only [l, Fin.getElem_fin, List.getElem_ofFn, turnAt] at hk
        obtain ⟨hkB, hgk⟩ := (mem_fiberAt_iff _ _ _ _ _ _).mp hk
        have heq := eB.injective (hkr.trans hgk)
        exact Fin.ext (congrArg Fin.val (congrArg Subtype.val heq)).symm⟩

private lemma toHotellingData_f_val {m n : ℕ} (p : HotellingProtocol m n) (x : Fin m) :
    ((toHotellingData p).2.2.2.1.1 x).1 =
      (truePosEquiv ProtocolSymbol.hasA (p.1.map HotellingTurn.toSymbol)
        ⟨⟨firstIdxIn (fun (t : HotellingTurn m n) ↦ decide (x ∈ t.aliceMoves)) p.1,
          by rw [List.length_map]; exact firstIdxIn_lt
              (fun (t : HotellingTurn m n) ↦ decide (x ∈ t.aliceMoves))
              (by obtain ⟨k, hk, _⟩ := p.2.2.1 x; exact ⟨k, decide_eq_true hk⟩)⟩,
         by
           have hx := of_decide_eq_true (firstIdxIn_spec
             (fun (t : HotellingTurn m n) ↦ decide (x ∈ t.aliceMoves))
             (by obtain ⟨k, hk, _⟩ := p.2.2.1 x; exact ⟨k, decide_eq_true hk⟩))
           simp only [Fin.getElem_fin, List.getElem_map, HotellingTurn.hasA_toSymbol]
           exact ⟨x, hx⟩⟩).1 := rfl

private lemma toHotellingData_g_val {m n : ℕ} (p : HotellingProtocol m n) (y : Fin n) :
    ((toHotellingData p).2.2.2.2.1 y).1 =
      (truePosEquiv ProtocolSymbol.hasB (p.1.map HotellingTurn.toSymbol)
        ⟨⟨firstIdxIn (fun (t : HotellingTurn m n) ↦ decide (y ∈ t.bobMoves)) p.1,
          by rw [List.length_map]; exact firstIdxIn_lt
              (fun (t : HotellingTurn m n) ↦ decide (y ∈ t.bobMoves))
              (by obtain ⟨k, hk, _⟩ := p.2.2.2 y; exact ⟨k, decide_eq_true hk⟩)⟩,
         by
           have hy := of_decide_eq_true (firstIdxIn_spec
             (fun (t : HotellingTurn m n) ↦ decide (y ∈ t.bobMoves))
             (by obtain ⟨k, hk, _⟩ := p.2.2.2 y; exact ⟨k, decide_eq_true hk⟩))
           simp only [Fin.getElem_fin, List.getElem_map, HotellingTurn.hasB_toSymbol]
           exact ⟨y, hy⟩⟩).1 := rfl

private lemma ofHotellingData_length {m n : ℕ}
    (d : Σ (i : Fin (m + 1)) (j : Fin (n + 1)),
      SimpleProtocol i.1 j.1 ×
        { f : Fin m → Fin i.1 // Function.Surjective f } ×
        { g : Fin n → Fin j.1 // Function.Surjective g }) :
    (ofHotellingData d).1.length = d.2.2.1.1.length := by
  dsimp only [ofHotellingData]
  exact List.length_ofFn

private lemma ofHotellingData_getElem_turn_aliceMoves {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) (w : List ProtocolSymbol)
    (hadj : IsNoAdjacentSolo w) (hA : countA w = i.1) (hB : countB w = j.1)
    (f : Fin m → Fin i.1) (hf : Function.Surjective f)
    (g : Fin n → Fin j.1) (hg : Function.Surjective g)
    (k : Fin w.length) :
    ((ofHotellingData (⟨i, j, ⟨w, hadj, hA, hB⟩, ⟨f, hf⟩, ⟨g, hg⟩⟩ :
      Σ (i : Fin (m + 1)) (j : Fin (n + 1)),
        SimpleProtocol i.1 j.1 ×
          { f : Fin m → Fin i.1 // Function.Surjective f } ×
          { g : Fin n → Fin j.1 // Function.Surjective g })).1[k.1]'
      (by dsimp only [ofHotellingData]; rw [List.length_ofFn]; exact k.2)).aliceMoves =
      fiberAt ProtocolSymbol.hasA w
        ((truePosEquiv ProtocolSymbol.hasA w).trans (finCongr hA)) f k := by
  dsimp only [ofHotellingData]
  exact congrArg HotellingTurn.aliceMoves (List.getElem_ofFn _)

private lemma ofHotellingData_getElem_turn_bobMoves {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) (w : List ProtocolSymbol)
    (hadj : IsNoAdjacentSolo w) (hA : countA w = i.1) (hB : countB w = j.1)
    (f : Fin m → Fin i.1) (hf : Function.Surjective f)
    (g : Fin n → Fin j.1) (hg : Function.Surjective g)
    (k : Fin w.length) :
    ((ofHotellingData (⟨i, j, ⟨w, hadj, hA, hB⟩, ⟨f, hf⟩, ⟨g, hg⟩⟩ :
      Σ (i : Fin (m + 1)) (j : Fin (n + 1)),
        SimpleProtocol i.1 j.1 ×
          { f : Fin m → Fin i.1 // Function.Surjective f } ×
          { g : Fin n → Fin j.1 // Function.Surjective g })).1[k.1]'
      (by dsimp only [ofHotellingData]; rw [List.length_ofFn]; exact k.2)).bobMoves =
      fiberAt ProtocolSymbol.hasB w
        ((truePosEquiv ProtocolSymbol.hasB w).trans (finCongr hB)) g k := by
  dsimp only [ofHotellingData]
  exact congrArg HotellingTurn.bobMoves (List.getElem_ofFn _)

private lemma toHotellingData_ofHotellingData_f {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) (w : List ProtocolSymbol)
    (hadj : IsNoAdjacentSolo w) (hA : countA w = i.1) (hB : countB w = j.1)
    (f : Fin m → Fin i.1) (hf : Function.Surjective f)
    (g : Fin n → Fin j.1) (hg : Function.Surjective g)
    (p : HotellingProtocol m n)
    (hp : p = ofHotellingData (⟨i, j, ⟨w, hadj, hA, hB⟩, ⟨f, hf⟩, ⟨g, hg⟩⟩ :
      Σ (i : Fin (m + 1)) (j : Fin (n + 1)),
        SimpleProtocol i.1 j.1 ×
          { f : Fin m → Fin i.1 // Function.Surjective f } ×
          { g : Fin n → Fin j.1 // Function.Surjective g }))
    (hmap : p.1.map HotellingTurn.toSymbol = w) (x : Fin m) :
    ((toHotellingData p).2.2.2.1.1 x).1 = (f x).1 := by
  have hA' : w.countP ProtocolSymbol.hasA = i.1 := hA
  let eA : { k : Fin w.length // w[k].hasA = true } ≃ Fin i.1 :=
    (truePosEquiv ProtocolSymbol.hasA w).trans (finCongr hA')
  let predA (t : HotellingTurn m n) : Bool := decide (x ∈ t.aliceMoves)
  have hexA : ∃ k : Fin p.1.length, predA ((p.1 : List (HotellingTurn m n))[k.1]'k.2) = true := by
    obtain ⟨k, hk, _⟩ := p.2.2.1 x; exact ⟨k, decide_eq_true hk⟩
  let turnA : Fin p.1.length := ⟨firstIdxIn predA p.1, firstIdxIn_lt predA hexA⟩
  have hturnA_mem : x ∈ p.1[turnA.1].aliceMoves := by
    simpa [Fin.getElem_fin] using
      (of_decide_eq_true (firstIdxIn_spec predA hexA) : x ∈ p.1[turnA].aliceMoves)
  have hlen : p.1.length = w.length := by rw [hp]; exact ofHotellingData_length _
  let k₀ : Fin w.length := ⟨turnA.1, hlen ▸ turnA.2⟩
  have hx_fib : x ∈ fiberAt ProtocolSymbol.hasA w eA f k₀ := by
    have hturnA_mem' : x ∈ ((ofHotellingData (⟨i, j, ⟨w, hadj, hA, hB⟩, ⟨f, hf⟩, ⟨g, hg⟩⟩ :
        Σ (i : Fin (m + 1)) (j : Fin (n + 1)),
          SimpleProtocol i.1 j.1 ×
            { f : Fin m → Fin i.1 // Function.Surjective f } ×
            { g : Fin n → Fin j.1 // Function.Surjective g })).1[k₀.1]'
        (by rw [ofHotellingData_length]; exact k₀.2)).aliceMoves := by
      simpa [hp] using hturnA_mem
    rw [ofHotellingData_getElem_turn_aliceMoves i j w hadj hA hB f hf g hg k₀] at hturnA_mem'
    exact hturnA_mem'
  obtain ⟨hk₀A, hfx⟩ := (mem_fiberAt_iff _ _ _ _ _ _).mp hx_fib
  rw [toHotellingData_f_val, hfx]
  simp only [eA, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  exact truePosEquiv_val_heq ProtocolSymbol.hasA hmap _ ⟨k₀, hk₀A⟩ rfl

private lemma toHotellingData_ofHotellingData_g {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) (w : List ProtocolSymbol)
    (hadj : IsNoAdjacentSolo w) (hA : countA w = i.1) (hB : countB w = j.1)
    (f : Fin m → Fin i.1) (hf : Function.Surjective f)
    (g : Fin n → Fin j.1) (hg : Function.Surjective g)
    (p : HotellingProtocol m n)
    (hp : p = ofHotellingData (⟨i, j, ⟨w, hadj, hA, hB⟩, ⟨f, hf⟩, ⟨g, hg⟩⟩ :
      Σ (i : Fin (m + 1)) (j : Fin (n + 1)),
        SimpleProtocol i.1 j.1 ×
          { f : Fin m → Fin i.1 // Function.Surjective f } ×
          { g : Fin n → Fin j.1 // Function.Surjective g }))
    (hmap : p.1.map HotellingTurn.toSymbol = w) (y : Fin n) :
    ((toHotellingData p).2.2.2.2.1 y).1 = (g y).1 := by
  have hB' : w.countP ProtocolSymbol.hasB = j.1 := hB
  let eB : { k : Fin w.length // w[k].hasB = true } ≃ Fin j.1 :=
    (truePosEquiv ProtocolSymbol.hasB w).trans (finCongr hB')
  let predB (t : HotellingTurn m n) : Bool := decide (y ∈ t.bobMoves)
  have hexB : ∃ k : Fin p.1.length, predB ((p.1 : List (HotellingTurn m n))[k.1]'k.2) = true := by
    obtain ⟨k, hk, _⟩ := p.2.2.2 y; exact ⟨k, decide_eq_true hk⟩
  let turnB : Fin p.1.length := ⟨firstIdxIn predB p.1, firstIdxIn_lt predB hexB⟩
  have hturnB_mem : y ∈ p.1[turnB.1].bobMoves := by
    simpa [Fin.getElem_fin] using
      (of_decide_eq_true (firstIdxIn_spec predB hexB) : y ∈ p.1[turnB].bobMoves)
  have hlen : p.1.length = w.length := by rw [hp]; exact ofHotellingData_length _
  let k₀ : Fin w.length := ⟨turnB.1, hlen ▸ turnB.2⟩
  have hy_fib : y ∈ fiberAt ProtocolSymbol.hasB w eB g k₀ := by
    have hturnB_mem' : y ∈ ((ofHotellingData (⟨i, j, ⟨w, hadj, hA, hB⟩, ⟨f, hf⟩, ⟨g, hg⟩⟩ :
        Σ (i : Fin (m + 1)) (j : Fin (n + 1)),
          SimpleProtocol i.1 j.1 ×
            { f : Fin m → Fin i.1 // Function.Surjective f } ×
            { g : Fin n → Fin j.1 // Function.Surjective g })).1[k₀.1]'
        (by rw [ofHotellingData_length]; exact k₀.2)).bobMoves := by
      simpa [hp] using hturnB_mem
    rw [ofHotellingData_getElem_turn_bobMoves i j w hadj hA hB f hf g hg k₀] at hturnB_mem'
    exact hturnB_mem'
  obtain ⟨hk₀B, hgy⟩ := (mem_fiberAt_iff _ _ _ _ _ _).mp hy_fib
  rw [toHotellingData_g_val, hgy]
  simp only [eB, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  exact truePosEquiv_val_heq ProtocolSymbol.hasB hmap _ ⟨k₀, hk₀B⟩ rfl

/-- Explicit bijection decomposing `HotellingProtocol m n` into a simple `(i, j)`-protocol with
`0 ≤ i ≤ m` and `0 ≤ j ≤ n`, together with surjections from `Fin m` onto `Fin i` and from
`Fin n` onto `Fin j` assigning each player's strategy sets to their move occurrences. -/
noncomputable def hotellingProtocolEquiv (m n : ℕ) :
    HotellingProtocol m n ≃
      Σ (i : Fin (m + 1)) (j : Fin (n + 1)),
        SimpleProtocol i.1 j.1 ×
          { f : Fin m → Fin i.1 // Function.Surjective f } ×
          { g : Fin n → Fin j.1 // Function.Surjective g } where
  toFun := toHotellingData
  invFun := ofHotellingData
  left_inv p := by
    apply Subtype.ext
    apply List.ext_getElem
    · dsimp only [ofHotellingData, toHotellingData]; simp only [List.length_ofFn, List.length_map]
    · intro idx h1 h2
      let kw : Fin (p.1.map HotellingTurn.toSymbol).length := ⟨idx, by simp [h2]⟩
      have hget : (ofHotellingData (toHotellingData p)).1[idx]'h1 =
          { aliceMoves := fiberAt ProtocolSymbol.hasA (p.1.map HotellingTurn.toSymbol)
              ((truePosEquiv ProtocolSymbol.hasA (p.1.map HotellingTurn.toSymbol)).trans
                (finCongr (by simp [toHotellingData, countA_def, List.countP_map])))
              (toHotellingData p).2.2.2.1.1 kw,
            bobMoves := fiberAt ProtocolSymbol.hasB (p.1.map HotellingTurn.toSymbol)
              ((truePosEquiv ProtocolSymbol.hasB (p.1.map HotellingTurn.toSymbol)).trans
                (finCongr (by simp [toHotellingData, countB_def, List.countP_map])))
              (toHotellingData p).2.2.2.2.1 kw,
            nonempty := _ } := List.getElem_ofFn h1
      rw [hget]
      ext x
      · rw [mem_fiberAt_iff]
        simp only [toHotellingData]
        constructor
        · rintro ⟨hkA, hfx⟩
          let predA (t : HotellingTurn m n) : Bool := decide (x ∈ t.aliceMoves)
          have hexA : ∃ k : Fin p.1.length, predA p.1[k] = true := by
            obtain ⟨k, hk, _⟩ := p.2.2.1 x; exact ⟨k, decide_eq_true hk⟩
          let turnA : Fin p.1.length := ⟨firstIdxIn predA p.1, firstIdxIn_lt predA hexA⟩
          have hturnA_mem : x ∈ p.1[turnA].aliceMoves :=
            of_decide_eq_true (firstIdxIn_spec predA hexA)
          have hinj := (truePosEquiv ProtocolSymbol.hasA (p.1.map HotellingTurn.toSymbol)).injective
            hfx
          have hidx_eq : turnA.1 = idx := congrArg Fin.val (congrArg Subtype.val hinj)
          simpa [Fin.getElem_fin, hidx_eq] using hturnA_mem
        · intro hx
          have hkA : (p.1.map HotellingTurn.toSymbol)[kw].hasA = true := by
            simp only [kw, Fin.getElem_fin, List.getElem_map, HotellingTurn.hasA_toSymbol]
            exact ⟨x, hx⟩
          refine ⟨hkA, ?_⟩
          let predA (t : HotellingTurn m n) : Bool := decide (x ∈ t.aliceMoves)
          have hexA : ∃ k : Fin p.1.length, predA p.1[k] = true :=
            ⟨⟨idx, h2⟩, decide_eq_true hx⟩
          let turnA : Fin p.1.length := ⟨firstIdxIn predA p.1, firstIdxIn_lt predA hexA⟩
          have hturnA_mem : x ∈ p.1[turnA].aliceMoves :=
            of_decide_eq_true (firstIdxIn_spec predA hexA)
          have hk_eq : turnA.1 = idx :=
            congrArg Fin.val (((p.2.2.1 x).choose_spec.2 turnA hturnA_mem).trans
              ((p.2.2.1 x).choose_spec.2 ⟨idx, h2⟩ hx).symm)
          congr 1; exact Subtype.ext (Fin.ext hk_eq)
      · rw [mem_fiberAt_iff]
        simp only [toHotellingData]
        constructor
        · rintro ⟨hkB, hgy⟩
          let predB (t : HotellingTurn m n) : Bool := decide (x ∈ t.bobMoves)
          have hexB : ∃ k : Fin p.1.length, predB p.1[k] = true := by
            obtain ⟨k, hk, _⟩ := p.2.2.2 x; exact ⟨k, decide_eq_true hk⟩
          let turnB : Fin p.1.length := ⟨firstIdxIn predB p.1, firstIdxIn_lt predB hexB⟩
          have hturnB_mem : x ∈ p.1[turnB].bobMoves :=
            of_decide_eq_true (firstIdxIn_spec predB hexB)
          have hinj := (truePosEquiv ProtocolSymbol.hasB (p.1.map HotellingTurn.toSymbol)).injective
            hgy
          have hidx_eq : turnB.1 = idx := congrArg Fin.val (congrArg Subtype.val hinj)
          simpa [Fin.getElem_fin, hidx_eq] using hturnB_mem
        · intro hy
          have hkB : (p.1.map HotellingTurn.toSymbol)[kw].hasB = true := by
            simp only [kw, Fin.getElem_fin, List.getElem_map, HotellingTurn.hasB_toSymbol]
            exact ⟨x, hy⟩
          refine ⟨hkB, ?_⟩
          let predB (t : HotellingTurn m n) : Bool := decide (x ∈ t.bobMoves)
          have hexB : ∃ k : Fin p.1.length, predB p.1[k] = true :=
            ⟨⟨idx, h2⟩, decide_eq_true hy⟩
          let turnB : Fin p.1.length := ⟨firstIdxIn predB p.1, firstIdxIn_lt predB hexB⟩
          have hturnB_mem : x ∈ p.1[turnB].bobMoves :=
            of_decide_eq_true (firstIdxIn_spec predB hexB)
          have hk_eq : turnB.1 = idx :=
            congrArg Fin.val (((p.2.2.2 x).choose_spec.2 turnB hturnB_mem).trans
              ((p.2.2.2 x).choose_spec.2 ⟨idx, h2⟩ hy).symm)
          congr 1; exact Subtype.ext (Fin.ext hk_eq)
  right_inv d := by
    rcases d with ⟨i, j, ⟨w, hadj, hA, hB⟩, ⟨f, hf⟩, ⟨g, hg⟩⟩
    let d₀ : Σ (i : Fin (m + 1)) (j : Fin (n + 1)),
        SimpleProtocol i.1 j.1 ×
          { f : Fin m → Fin i.1 // Function.Surjective f } ×
          { g : Fin n → Fin j.1 // Function.Surjective g } :=
      ⟨i, j, ⟨w, hadj, hA, hB⟩, ⟨f, hf⟩, ⟨g, hg⟩⟩
    obtain ⟨p, hp⟩ : ∃ p, p = ofHotellingData d₀ := ⟨ofHotellingData d₀, rfl⟩
    have hmap : p.1.map HotellingTurn.toSymbol = w := by
      subst hp
      apply List.ext_getElem
      · dsimp only [ofHotellingData, d₀]; simp only [List.length_map, List.length_ofFn]
      · intro idx _ h2
        simp only [ofHotellingData, d₀, List.getElem_map, List.getElem_ofFn]
        have hA' : w.countP ProtocolSymbol.hasA = i.1 := hA
        have hB' : w.countP ProtocolSymbol.hasB = j.1 := hB
        let eA : { k : Fin w.length // w[k].hasA = true } ≃ Fin i.1 :=
          (truePosEquiv ProtocolSymbol.hasA w).trans (finCongr hA')
        let eB : { k : Fin w.length // w[k].hasB = true } ≃ Fin j.1 :=
          (truePosEquiv ProtocolSymbol.hasB w).trans (finCongr hB')
        let kidx : Fin w.length := ⟨idx, h2⟩
        change (⟨fiberAt ProtocolSymbol.hasA w eA f kidx, fiberAt ProtocolSymbol.hasB w eB g kidx,
          _⟩ : HotellingTurn m n).toSymbol = w[kidx]
        rcases hs : w[kidx] with _ | _ | _
        · have hkA : w[kidx].hasA = true := by simp [hs]
          have hkB : ¬w[kidx].hasB = true := by simp [hs]
          obtain ⟨x, hx⟩ := hf (eA ⟨kidx, hkA⟩)
          rw [HotellingTurn.toSymbol_eq_A_iff]
          refine ⟨⟨x, (mem_fiberAt_iff _ _ _ _ _ _).mpr ⟨hkA, hx⟩⟩, ?_⟩
          rintro ⟨y, hy⟩; obtain ⟨hB'', _⟩ := (mem_fiberAt_iff _ _ _ _ _ _).mp hy; exact hkB hB''
        · have hkA : ¬w[kidx].hasA = true := by simp [hs]
          have hkB : w[kidx].hasB = true := by simp [hs]
          obtain ⟨y, hy⟩ := hg (eB ⟨kidx, hkB⟩)
          rw [HotellingTurn.toSymbol_eq_B_iff]
          refine ⟨?_, ⟨y, (mem_fiberAt_iff _ _ _ _ _ _).mpr ⟨hkB, hy⟩⟩⟩
          rintro ⟨x, hx⟩; obtain ⟨hA'', _⟩ := (mem_fiberAt_iff _ _ _ _ _ _).mp hx; exact hkA hA''
        · have hkA : w[kidx].hasA = true := by simp [hs]
          have hkB : w[kidx].hasB = true := by simp [hs]
          obtain ⟨x, hx⟩ := hf (eA ⟨kidx, hkA⟩)
          obtain ⟨y, hy⟩ := hg (eB ⟨kidx, hkB⟩)
          rw [HotellingTurn.toSymbol_eq_AB_iff]
          exact ⟨⟨x, (mem_fiberAt_iff _ _ _ _ _ _).mpr ⟨hkA, hx⟩⟩,
            ⟨y, (mem_fiberAt_iff _ _ _ _ _ _).mpr ⟨hkB, hy⟩⟩⟩
    have hi_val : countA (p.1.map HotellingTurn.toSymbol) = i.1 := by rw [hmap, hA]
    have hj_val : countB (p.1.map HotellingTurn.toSymbol) = j.1 := by rw [hmap, hB]
    have hi_eq : (toHotellingData p).1 = i := Fin.ext hi_val
    have hj_eq : (toHotellingData p).2.1 = j := Fin.ext hj_val
    rw [← hp]
    change (⟨(toHotellingData p).1, (toHotellingData p).2.1, (toHotellingData p).2.2⟩ :
        Σ (i : Fin (m + 1)) (j : Fin (n + 1)),
          SimpleProtocol i.1 j.1 ×
            { f : Fin m → Fin i.1 // Function.Surjective f } ×
            { g : Fin n → Fin j.1 // Function.Surjective g }) = d₀
    refine simple_sigma_ext hi_eq hj_eq ?_
    refine simple_triple_heq
      (s₁ := (toHotellingData p).2.2.1) (s₂ := ⟨w, hadj, hA, hB⟩)
      (f₁ := (toHotellingData p).2.2.2.1) (f₂ := ⟨f, hf⟩)
      (g₁ := (toHotellingData p).2.2.2.2) (g₂ := ⟨g, hg⟩)
      hi_val hj_val hmap
      (toHotellingData_ofHotellingData_f i j w hadj hA hB f hf g hg p hp hmap)
      (toHotellingData_ofHotellingData_g i j w hadj hA hB f hf g hg p hp hmap)

/-- The underlying simple protocol extracted by `hotellingProtocolEquiv` is obtained by mapping
each turn to its participation symbol via `HotellingTurn.toSymbol`. -/
@[simp] theorem hotellingProtocolEquiv_simpleProtocol_val {m n : ℕ} (p : HotellingProtocol m n) :
    (hotellingProtocolEquiv m n p).2.2.1.1 = p.1.map HotellingTurn.toSymbol := by
  rfl

/-- Exact enumeration of Hotelling protocols in terms of Stirling numbers of the second kind and
simple protocol counts $t(i, j)$:
$$u(m, n) = \sum_{i = 0}^{m} \sum_{j = 0}^{n} i!\, j!\, \genfrac{\{}{\}}{0pt}{}{m}{i}
  \genfrac{\{}{\}}{0pt}{}{n}{j} t(i, j).$$ -/
theorem uNum_eq_sum (m n : ℕ) :
    uNum m n = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
      i.factorial * j.factorial * m.stirlingSecond i * n.stirlingSecond j * tNum i j := by
  classical
  rw [uNum_def, Fintype.card_congr (hotellingProtocolEquiv m n), Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun i ↦ Fintype.card
      ((j : Fin (n + 1)) × SimpleProtocol i j.1 ×
        { f : Fin m → Fin i // Function.Surjective f } ×
        { g : Fin n → Fin j.1 // Function.Surjective g }))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun j ↦ Fintype.card
      (SimpleProtocol i j ×
        { f : Fin m → Fin i // Function.Surjective f } ×
        { g : Fin n → Fin j // Function.Surjective g }))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_prod, ← tNum_def,
    Fintype.card_surjective, Fintype.card_surjective,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

/-! ### Non-vacuity, boundary values, and benchmark table checks -/

/-- Canonical inhabitation witness showing `HotellingProtocol m n` is nonempty for all `m, n`. -/
instance instNonemptyHotellingProtocol (m n : ℕ) : Nonempty (HotellingProtocol m n) := by
  by_cases h0 : m = 0 ∧ n = 0
  · rcases h0 with ⟨rfl, rfl⟩
    exact ⟨⟨[], by simp⟩⟩
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty ∨
        (Finset.univ : Finset (Fin n)).Nonempty := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · right
        have : NeZero n := ⟨by omega⟩
        exact Finset.univ_nonempty
      · left
        have : NeZero m := ⟨by omega⟩
        exact Finset.univ_nonempty
    let t : HotellingTurn m n := ⟨Finset.univ, Finset.univ, hne⟩
    refine ⟨⟨[t], ?_⟩⟩
    refine ⟨isNoAdjacentIdle_singleton t, ?_, ?_⟩
    · intro x
      refine ⟨⟨0, Nat.zero_lt_one⟩, by simp [t], ?_⟩
      intro k _
      exact Fin.ext (Nat.lt_one_iff.mp k.2)
    · intro y
      refine ⟨⟨0, Nat.zero_lt_one⟩, by simp [t], ?_⟩
      intro k _
      exact Fin.ext (Nat.lt_one_iff.mp k.2)

/-- Strict positivity of $u(m, n)$ for all $m, n \in \mathbb{N}$. -/
theorem uNum_pos (m n : ℕ) : 0 < uNum m n := Fintype.card_pos

/-- Boundary evaluation $u(0, n) = 1$ for all $n \in \mathbb{N}$. -/
@[simp] theorem uNum_zero_left (n : ℕ) : uNum 0 n = 1 := by
  rw [uNum_eq_sum]
  rcases n with _ | n
  · norm_num [Finset.sum_range_succ, Nat.stirlingSecond]
  · simp only [zero_add, Finset.sum_range_one, Nat.factorial_zero, Nat.stirlingSecond_zero, one_mul]
    rw [Finset.sum_range_succ']
    simp only [Nat.stirlingSecond_succ_zero, mul_zero, zero_mul, add_zero]
    rw [Finset.sum_eq_single 0]
    · simp [Nat.stirlingSecond_one_right]
    · intro j _ hj0
      rw [tNum_eq_zero_of_zero_ge_two (by omega), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) hmem

/-- Boundary evaluation $u(m, 0) = 1$ for all $m \in \mathbb{N}$. -/
@[simp] theorem uNum_zero_right (m : ℕ) : uNum m 0 = 1 := by
  rw [uNum_comm, uNum_zero_left]

/-- Benchmark value $u(0, 0) = 1$. -/
theorem uNum_zero_zero : uNum 0 0 = 1 := uNum_zero_left 0

/-- Benchmark value $u(1, 1) = 3$. -/
theorem uNum_one_one : uNum 1 1 = 3 := by
  rw [uNum_eq_sum]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond]

/-- Benchmark value $u(2, 1) = 9$. -/
theorem uNum_two_one : uNum 2 1 = 9 := by
  rw [uNum_eq_sum]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond]

/-- Benchmark value $u(1, 2) = 9$. -/
theorem uNum_one_two : uNum 1 2 = 9 := by
  rw [uNum_comm, uNum_two_one]

/-- Benchmark value $u(2, 2) = 51$. -/
theorem uNum_two_two : uNum 2 2 = 51 := by
  rw [uNum_eq_sum]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond, tNum_two_two]

private lemma tNum_three_one_eq : tNum 3 1 = 1 := by
  have hex11 : extChoose 1 1 = 1 := extChoose_natCast 1 1
  rw [tNum_eq_double_sum (by decide : 1 ≤ 3)]
  norm_num [Finset.sum_range_succ, hex11]

private lemma tNum_one_three_eq : tNum 1 3 = 1 := by
  rw [tNum_comm, tNum_three_one_eq]

/-- Benchmark value $u(3, 1) = 27$. -/
theorem uNum_three_one : uNum 3 1 = 27 := by
  rw [uNum_eq_sum]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial, tNum_three_one_eq]

/-- Benchmark value $u(3, 3) = 2067$. -/
theorem uNum_three_three : uNum 3 3 = 2067 := by
  rw [uNum_eq_sum]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial, tNum_two_two,
    tNum_three_one_eq, tNum_one_three_eq, tNum_three_two, tNum_two_three, tNum_three_three]

end Papers.arxiv_2607_17102
