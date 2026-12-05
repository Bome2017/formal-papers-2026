module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi, "First server's effect on
   the expected number of games in tennis", arXiv:2605.04867, https://arxiv.org/abs/2605.04867.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import Mathlib.Tactic.FinCases

/-!
# Finite Tennis Server, Parity, and Set-Score Types (`arXiv:2605.04867`)

This module formalizes the finite carriers for tennis players (`Server`), set game-length parities
(`Parity`), and the 14 terminal tiebreak-set scores (`SetScore`), together with their bundled
equivalences (`serverEquivBool`, `parityEquivBool`, `setScoreEquivFin`), canonical `Fintype` and
discrete `MeasurableSpace` instances, finite summation decompositions (`sum_server`, `sum_parity`,
`sum_setScore`), and server-relative score accessors (`firstGames`, `secondGames`, `totalGames`,
`parity`, `gamesOf`, `winner`, `margin`, `nextServer`, `swapScore`).

## Main declarations

* `Papers.arxiv_2605_04867.Server`, `Papers.arxiv_2605_04867.serverEquivBool`,
  `Papers.arxiv_2605_04867.Server.other`, `Papers.arxiv_2605_04867.sum_server`: two-player
  server type `{A, B}`, equivalence with `Bool`, involution `other`, and sum expansion.
* `Papers.arxiv_2605_04867.Parity`, `Papers.arxiv_2605_04867.parityEquivBool`,
  `Papers.arxiv_2605_04867.Parity.fromNat`, `Papers.arxiv_2605_04867.Parity.swap`,
  `Papers.arxiv_2605_04867.sum_parity`: set-length parity `{even, odd}`, equivalence with `Bool`,
  natural-number parity map, involution `swap`, and sum expansion.
* `Papers.arxiv_2605_04867.SetScore`, `Papers.arxiv_2605_04867.setScoreEquivFin`,
  `Papers.arxiv_2605_04867.sum_setScore`: 14 terminal set scores (`n-m` with `n` won by the
  initial server), equivalence with `Fin 14` with `@[simp]` evaluation lemmas, and sum expansion.
* `Papers.arxiv_2605_04867.SetScore.firstGames`, `Papers.arxiv_2605_04867.SetScore.secondGames`,
  `Papers.arxiv_2605_04867.SetScore.totalGames`, `Papers.arxiv_2605_04867.SetScore.parity`,
  `Papers.arxiv_2605_04867.SetScore.gamesOf`, `Papers.arxiv_2605_04867.SetScore.winner`,
  `Papers.arxiv_2605_04867.SetScore.margin`, `Papers.arxiv_2605_04867.SetScore.nextServer`,
  `Papers.arxiv_2605_04867.SetScore.swapScore`: score accessors, tiebreak-inclusive total games,
  server alternation parity, and server-receiver swap identities.

## Source correspondence

`main_2.tex`:
* Section 1 (`\eqref{NK18}`, `\eqref{NK23}`, lines 92–100): `Server`, `SetScore`.
* Section 3 (`\label{claim:set_transition}`, lines 273–344): `Parity`, `SetScore.parity`,
  `SetScore.winner`, `SetScore.nextServer`.
* Section 4.4 (lines 509–516): `SetScore.totalGames` (counting a tiebreak as one game),
  `SetScore.nextServer`.
* Appendix (lines 623–656): `SetScore.firstGames`, `SetScore.secondGames`, `SetScore.swapScore`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2605_04867

section FiniteTypes

/-- Player serving first (or winning a point, game, or set) in a two-player tennis match. -/
inductive Server | A | B deriving DecidableEq, Inhabited, Repr

/-- Equivalence between `Papers.arxiv_2605_04867.Server` and `Bool`. -/
def serverEquivBool : Server ≃ Bool where
  toFun | .A => true | .B => false
  invFun | true => .A | false => .B
  left_inv σ := by cases σ <;> rfl
  right_inv b := by cases b <;> rfl

/-- Unfolding formula for `Papers.arxiv_2605_04867.serverEquivBool`. -/
lemma serverEquivBool_def :
    serverEquivBool =
      { toFun := fun σ ↦ match σ with | .A => true | .B => false
        invFun := fun b ↦ match b with | true => .A | false => .B
        left_inv := fun σ ↦ by cases σ <;> rfl
        right_inv := fun b ↦ by cases b <;> rfl } := rfl

@[simp, grind =] lemma serverEquivBool_A : serverEquivBool .A = true := rfl
@[simp, grind =] lemma serverEquivBool_B : serverEquivBool .B = false := rfl
@[simp, grind =] lemma serverEquivBool_symm_true : serverEquivBool.symm true = .A := rfl
@[simp, grind =] lemma serverEquivBool_symm_false : serverEquivBool.symm false = .B := rfl

/-- Canonical `Fintype` instance on `Papers.arxiv_2605_04867.Server` via `Bool`. -/
instance instFintypeServer : Fintype Server := Fintype.ofEquiv Bool serverEquivBool.symm

/-- Canonical discrete `MeasurableSpace` instance on `Papers.arxiv_2605_04867.Server`. -/
instance instMeasurableSpaceServer : MeasurableSpace Server := ⊤

/-- Discrete measurability of all subsets of `Papers.arxiv_2605_04867.Server`. -/
instance instDiscreteMeasurableSpaceServer : DiscreteMeasurableSpace Server := ⟨fun _ ↦ trivial⟩

@[simp] lemma card_server : Fintype.card Server = 2 := by
  rw [Fintype.card_congr serverEquivBool, Fintype.card_bool]

/-- The opponent of a player `σ : Server`. -/
def Server.other : Server → Server | .A => .B | .B => .A

/-- Unfolding formula for `Papers.arxiv_2605_04867.Server.other`. -/
lemma Server.other_def (σ : Server) : σ.other = match σ with | .A => .B | .B => .A := rfl

@[simp, grind =] lemma Server.other_A : Server.other .A = .B := rfl
@[simp, grind =] lemma Server.other_B : Server.other .B = .A := rfl
@[simp, grind =] lemma Server.other_other (σ : Server) : σ.other.other = σ := by cases σ <;> rfl
@[simp] lemma Server.other_ne (σ : Server) : σ.other ≠ σ := by cases σ <;> decide
@[simp] lemma Server.ne_other (σ : Server) : σ ≠ σ.other := by cases σ <;> decide

/-- Expansion of a sum over `Papers.arxiv_2605_04867.Server` into its two players. -/
lemma sum_server {M : Type*} [AddCommMonoid M] (f : Server → M) :
    ∑ σ : Server, f σ = f .A + f .B := by
  rw [Fintype.sum_equiv serverEquivBool _ (fun b ↦ f (serverEquivBool.symm b)) (fun σ ↦ by simp)]
  simp

/-- Parity of the total number of games played in a set. -/
inductive Parity | even | odd deriving DecidableEq, Inhabited, Repr

/-- Equivalence between `Papers.arxiv_2605_04867.Parity` and `Bool`. -/
def parityEquivBool : Parity ≃ Bool where
  toFun | .even => true | .odd => false
  invFun | true => .even | false => .odd
  left_inv p := by cases p <;> rfl
  right_inv b := by cases b <;> rfl

/-- Unfolding formula for `Papers.arxiv_2605_04867.parityEquivBool`. -/
lemma parityEquivBool_def :
    parityEquivBool =
      { toFun := fun p ↦ match p with | .even => true | .odd => false
        invFun := fun b ↦ match b with | true => .even | false => .odd
        left_inv := fun p ↦ by cases p <;> rfl
        right_inv := fun b ↦ by cases b <;> rfl } := rfl

@[simp, grind =] lemma parityEquivBool_even : parityEquivBool .even = true := rfl
@[simp, grind =] lemma parityEquivBool_odd : parityEquivBool .odd = false := rfl
@[simp, grind =] lemma parityEquivBool_symm_true : parityEquivBool.symm true = .even := rfl
@[simp, grind =] lemma parityEquivBool_symm_false : parityEquivBool.symm false = .odd := rfl

/-- Canonical `Fintype` instance on `Papers.arxiv_2605_04867.Parity` via `Bool`. -/
instance instFintypeParity : Fintype Parity := Fintype.ofEquiv Bool parityEquivBool.symm

/-- Canonical discrete `MeasurableSpace` instance on `Papers.arxiv_2605_04867.Parity`. -/
instance instMeasurableSpaceParity : MeasurableSpace Parity := ⊤

/-- Discrete measurability of all subsets of `Papers.arxiv_2605_04867.Parity`. -/
instance instDiscreteMeasurableSpaceParity : DiscreteMeasurableSpace Parity := ⟨fun _ ↦ trivial⟩

@[simp] lemma card_parity : Fintype.card Parity = 2 := by
  rw [Fintype.card_congr parityEquivBool, Fintype.card_bool]

/-- Parity of a natural number `n` (`Parity.even` when `Even n`, `Parity.odd` otherwise). -/
def Parity.fromNat (n : ℕ) : Parity := if Even n then .even else .odd

/-- Unfolding formula for `Papers.arxiv_2605_04867.Parity.fromNat`. -/
lemma Parity.fromNat_def (n : ℕ) : Parity.fromNat n = if Even n then .even else .odd := rfl

/-- Swaps `Parity.even` and `Parity.odd`. -/
def Parity.swap : Parity → Parity | .even => .odd | .odd => .even

/-- Unfolding formula for `Papers.arxiv_2605_04867.Parity.swap`. -/
lemma Parity.swap_def (p : Parity) :
    p.swap = match p with | .even => .odd | .odd => .even := rfl

@[simp, grind =] lemma Parity.swap_even : Parity.swap .even = .odd := rfl
@[simp, grind =] lemma Parity.swap_odd : Parity.swap .odd = .even := rfl
@[simp, grind =] lemma Parity.swap_swap (p : Parity) : p.swap.swap = p := by cases p <;> rfl
@[simp] lemma Parity.swap_ne (p : Parity) : p.swap ≠ p := by cases p <;> decide
@[simp] lemma Parity.fromNat_zero : Parity.fromNat 0 = .even := by simp [Parity.fromNat]

/-- Parity of `1` is `Parity.odd`. -/
lemma Parity.fromNat_one : Parity.fromNat 1 = .odd := by simp [Parity.fromNat]

@[simp] lemma Parity.fromNat_succ (n : ℕ) : Parity.fromNat (n + 1) = (Parity.fromNat n).swap := by
  rw [Parity.fromNat, Parity.fromNat]
  by_cases hn : Even n
  · have hns : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr hn.add_one; simp [hn, hns]
  · have hns : Even (n + 1) := (Nat.not_even_iff_odd.mp hn).add_one; simp [hn, hns]

@[simp] lemma Parity.fromNat_eq_even_iff (n : ℕ) : Parity.fromNat n = .even ↔ Even n := by
  rw [Parity.fromNat]; split_ifs with hn <;> simp [hn]

@[simp] lemma Parity.fromNat_eq_odd_iff (n : ℕ) : Parity.fromNat n = .odd ↔ Odd n := by
  rw [Parity.fromNat, ← Nat.not_even_iff_odd]; split_ifs with hn <;> simp [hn]

/-- Expansion of a sum over `Papers.arxiv_2605_04867.Parity` into `.even` and `.odd`. -/
lemma sum_parity {M : Type*} [AddCommMonoid M] (f : Parity → M) :
    ∑ p : Parity, f p = f .even + f .odd := by
  rw [Fintype.sum_equiv parityEquivBool _ (fun b ↦ f (parityEquivBool.symm b)) (fun p ↦ by simp)]
  simp

/-- Terminal tiebreak-set score `n-m`, where `n` is the games won by the initial server and `m`
is the games won by the initial receiver. -/
inductive SetScore
  | s60 | s61 | s62 | s63 | s64 | s75 | s76
  | s06 | s16 | s26 | s36 | s46 | s57 | s67
  deriving DecidableEq, Inhabited, Repr

/-- Equivalence between `Papers.arxiv_2605_04867.SetScore` and `Fin 14`. -/
def setScoreEquivFin : SetScore ≃ Fin 14 where
  toFun
    | .s60 => 0 | .s61 => 1 | .s62 => 2 | .s63 => 3 | .s64 => 4 | .s75 => 5 | .s76 => 6
    | .s06 => 7 | .s16 => 8 | .s26 => 9 | .s36 => 10 | .s46 => 11 | .s57 => 12 | .s67 => 13
  invFun
    | ⟨0, _⟩ => .s60 | ⟨1, _⟩ => .s61 | ⟨2, _⟩ => .s62 | ⟨3, _⟩ => .s63 | ⟨4, _⟩ => .s64
    | ⟨5, _⟩ => .s75 | ⟨6, _⟩ => .s76 | ⟨7, _⟩ => .s06 | ⟨8, _⟩ => .s16 | ⟨9, _⟩ => .s26
    | ⟨10, _⟩ => .s36 | ⟨11, _⟩ => .s46 | ⟨12, _⟩ => .s57 | ⟨13, _⟩ => .s67
  left_inv sc := by cases sc <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Unfolding formula for `Papers.arxiv_2605_04867.setScoreEquivFin`. -/
lemma setScoreEquivFin_def (sc : SetScore) :
    setScoreEquivFin sc = match sc with
      | .s60 => 0 | .s61 => 1 | .s62 => 2 | .s63 => 3 | .s64 => 4 | .s75 => 5 | .s76 => 6
      | .s06 => 7 | .s16 => 8 | .s26 => 9 | .s36 => 10 | .s46 => 11 | .s57 => 12 | .s67 => 13 :=
  rfl

@[simp, grind =] lemma setScoreEquivFin_s60 : setScoreEquivFin .s60 = 0 := rfl
@[simp, grind =] lemma setScoreEquivFin_s61 : setScoreEquivFin .s61 = 1 := rfl
@[simp, grind =] lemma setScoreEquivFin_s62 : setScoreEquivFin .s62 = 2 := rfl
@[simp, grind =] lemma setScoreEquivFin_s63 : setScoreEquivFin .s63 = 3 := rfl
@[simp, grind =] lemma setScoreEquivFin_s64 : setScoreEquivFin .s64 = 4 := rfl
@[simp, grind =] lemma setScoreEquivFin_s75 : setScoreEquivFin .s75 = 5 := rfl
@[simp, grind =] lemma setScoreEquivFin_s76 : setScoreEquivFin .s76 = 6 := rfl
@[simp, grind =] lemma setScoreEquivFin_s06 : setScoreEquivFin .s06 = 7 := rfl
@[simp, grind =] lemma setScoreEquivFin_s16 : setScoreEquivFin .s16 = 8 := rfl
@[simp, grind =] lemma setScoreEquivFin_s26 : setScoreEquivFin .s26 = 9 := rfl
@[simp, grind =] lemma setScoreEquivFin_s36 : setScoreEquivFin .s36 = 10 := rfl
@[simp, grind =] lemma setScoreEquivFin_s46 : setScoreEquivFin .s46 = 11 := rfl
@[simp, grind =] lemma setScoreEquivFin_s57 : setScoreEquivFin .s57 = 12 := rfl
@[simp, grind =] lemma setScoreEquivFin_s67 : setScoreEquivFin .s67 = 13 := rfl

@[simp, grind =] lemma setScoreEquivFin_symm_0 : setScoreEquivFin.symm 0 = .s60 := rfl
@[simp, grind =] lemma setScoreEquivFin_symm_1 : setScoreEquivFin.symm 1 = .s61 := rfl
@[simp, grind =] lemma setScoreEquivFin_symm_2 : setScoreEquivFin.symm 2 = .s62 := rfl
@[simp, grind =] lemma setScoreEquivFin_symm_3 : setScoreEquivFin.symm 3 = .s63 := rfl
@[simp, grind =] lemma setScoreEquivFin_symm_4 : setScoreEquivFin.symm 4 = .s64 := rfl
@[simp, grind =] lemma setScoreEquivFin_symm_5 : setScoreEquivFin.symm 5 = .s75 := rfl
@[simp, grind =] lemma setScoreEquivFin_symm_6 : setScoreEquivFin.symm 6 = .s76 := rfl
@[simp, grind =] lemma setScoreEquivFin_symm_7 : setScoreEquivFin.symm 7 = .s06 := rfl
@[simp, grind =] lemma setScoreEquivFin_symm_8 : setScoreEquivFin.symm 8 = .s16 := rfl
@[simp, grind =] lemma setScoreEquivFin_symm_9 : setScoreEquivFin.symm 9 = .s26 := rfl
@[simp, grind =] lemma setScoreEquivFin_symm_10 : setScoreEquivFin.symm 10 = .s36 := rfl
@[simp, grind =] lemma setScoreEquivFin_symm_11 : setScoreEquivFin.symm 11 = .s46 := rfl
@[simp, grind =] lemma setScoreEquivFin_symm_12 : setScoreEquivFin.symm 12 = .s57 := rfl
@[simp, grind =] lemma setScoreEquivFin_symm_13 : setScoreEquivFin.symm 13 = .s67 := rfl

/-- Canonical `Fintype` instance on `Papers.arxiv_2605_04867.SetScore` via `Fin 14`. -/
instance instFintypeSetScore : Fintype SetScore := Fintype.ofEquiv (Fin 14) setScoreEquivFin.symm

/-- Canonical discrete `MeasurableSpace` instance on `Papers.arxiv_2605_04867.SetScore`. -/
instance instMeasurableSpaceSetScore : MeasurableSpace SetScore := ⊤

/-- Discrete measurability of all subsets of `Papers.arxiv_2605_04867.SetScore`. -/
instance instDiscreteMeasurableSpaceSetScore : DiscreteMeasurableSpace SetScore := ⟨fun _ ↦ trivial⟩

@[simp] lemma card_setScore : Fintype.card SetScore = 14 := by
  rw [Fintype.card_congr setScoreEquivFin, Fintype.card_fin]

/-- Expansion of a sum over `Papers.arxiv_2605_04867.SetScore` into its 14 terminal scores. -/
lemma sum_setScore {M : Type*} [AddCommMonoid M] (f : SetScore → M) :
    ∑ sc : SetScore, f sc =
      f .s60 + f .s61 + f .s62 + f .s63 + f .s64 + f .s75 + f .s76 +
      f .s06 + f .s16 + f .s26 + f .s36 + f .s46 + f .s57 + f .s67 := by
  rw [Fintype.sum_equiv setScoreEquivFin _ (fun i ↦ f (setScoreEquivFin.symm i)) (fun sc ↦ by simp)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, setScoreEquivFin]
  simp only [← add_assoc]; rfl

/-- Number of games won by the initial server in a terminal set score. -/
def SetScore.firstGames : SetScore → ℕ
  | .s60 | .s61 | .s62 | .s63 | .s64 | .s67 => 6
  | .s75 | .s76 => 7
  | .s06 => 0 | .s16 => 1 | .s26 => 2 | .s36 => 3 | .s46 => 4 | .s57 => 5

/-- Unfolding formula for `Papers.arxiv_2605_04867.SetScore.firstGames`. -/
lemma SetScore.firstGames_def (sc : SetScore) :
    sc.firstGames = match sc with
      | .s60 | .s61 | .s62 | .s63 | .s64 | .s67 => 6
      | .s75 | .s76 => 7
      | .s06 => 0 | .s16 => 1 | .s26 => 2 | .s36 => 3 | .s46 => 4 | .s57 => 5 := rfl

/-- Number of games won by the initial receiver in a terminal set score. -/
def SetScore.secondGames : SetScore → ℕ
  | .s06 | .s16 | .s26 | .s36 | .s46 | .s76 => 6
  | .s57 | .s67 => 7
  | .s60 => 0 | .s61 => 1 | .s62 => 2 | .s63 => 3 | .s64 => 4 | .s75 => 5

/-- Unfolding formula for `Papers.arxiv_2605_04867.SetScore.secondGames`. -/
lemma SetScore.secondGames_def (sc : SetScore) :
    sc.secondGames = match sc with
      | .s06 | .s16 | .s26 | .s36 | .s46 | .s76 => 6
      | .s57 | .s67 => 7
      | .s60 => 0 | .s61 => 1 | .s62 => 2 | .s63 => 3 | .s64 => 4 | .s75 => 5 := rfl

/-- Total number of games (counting a tiebreak as one game) in a terminal set score. -/
def SetScore.totalGames (sc : SetScore) : ℕ := sc.firstGames + sc.secondGames

/-- Unfolding formula for `Papers.arxiv_2605_04867.SetScore.totalGames`. -/
lemma SetScore.totalGames_def (sc : SetScore) :
    sc.totalGames = sc.firstGames + sc.secondGames := rfl

/-- Game-length parity of a terminal set score. -/
def SetScore.parity (sc : SetScore) : Parity := Parity.fromNat sc.totalGames

/-- Unfolding formula for `Papers.arxiv_2605_04867.SetScore.parity`. -/
lemma SetScore.parity_def (sc : SetScore) : sc.parity = Parity.fromNat sc.totalGames := rfl

/-- Number of games won by player `p` when `σ` serves first and the set ends with score `sc`. -/
def SetScore.gamesOf (σ p : Server) (sc : SetScore) : ℕ :=
  if p = σ then sc.firstGames else sc.secondGames

/-- Unfolding formula for `Papers.arxiv_2605_04867.SetScore.gamesOf`. -/
lemma SetScore.gamesOf_def (σ p : Server) (sc : SetScore) :
    sc.gamesOf σ p = if p = σ then sc.firstGames else sc.secondGames := rfl

/-- Winner of the set when `σ` serves first and the set ends with score `sc`. -/
def SetScore.winner (σ : Server) (sc : SetScore) : Server :=
  if sc.secondGames < sc.firstGames then σ else σ.other

/-- Unfolding formula for `Papers.arxiv_2605_04867.SetScore.winner`. -/
lemma SetScore.winner_def (σ : Server) (sc : SetScore) :
    sc.winner σ = if sc.secondGames < sc.firstGames then σ else σ.other := rfl

/-- Game margin (`A`'s games minus `B`'s games) when `σ` serves first and the set ends `sc`. -/
def SetScore.margin (σ : Server) (sc : SetScore) : ℤ :=
  (sc.gamesOf σ .A : ℤ) - (sc.gamesOf σ .B : ℤ)

/-- Unfolding formula for `Papers.arxiv_2605_04867.SetScore.margin`. -/
lemma SetScore.margin_def (σ : Server) (sc : SetScore) :
    sc.margin σ = (sc.gamesOf σ .A : ℤ) - (sc.gamesOf σ .B : ℤ) := rfl

/-- Initial server of the following set when `σ` served first and the set ended `sc`. -/
def SetScore.nextServer (σ : Server) (sc : SetScore) : Server :=
  if Even sc.totalGames then σ else σ.other

/-- Unfolding formula for `Papers.arxiv_2605_04867.SetScore.nextServer`. -/
lemma SetScore.nextServer_def (σ : Server) (sc : SetScore) :
    sc.nextServer σ = if Even sc.totalGames then σ else σ.other := rfl

/-- Exchanges the roles of initial server and receiver in a terminal set score. -/
def SetScore.swapScore : SetScore → SetScore
  | .s60 => .s06 | .s61 => .s16 | .s62 => .s26 | .s63 => .s36 | .s64 => .s46
  | .s75 => .s57 | .s76 => .s67 | .s06 => .s60 | .s16 => .s61 | .s26 => .s62
  | .s36 => .s63 | .s46 => .s64 | .s57 => .s75 | .s67 => .s76

/-- Unfolding formula for `Papers.arxiv_2605_04867.SetScore.swapScore`. -/
lemma SetScore.swapScore_def (sc : SetScore) :
    sc.swapScore = match sc with
      | .s60 => .s06 | .s61 => .s16 | .s62 => .s26 | .s63 => .s36 | .s64 => .s46
      | .s75 => .s57 | .s76 => .s67 | .s06 => .s60 | .s16 => .s61 | .s26 => .s62
      | .s36 => .s63 | .s46 => .s64 | .s57 => .s75 | .s67 => .s76 := rfl

/-- In every terminal set score, the server and receiver win distinct numbers of games. -/
lemma SetScore.firstGames_ne_secondGames (sc : SetScore) : sc.firstGames ≠ sc.secondGames := by
  cases sc <;> decide

/-- Every terminal set score has at least `6` total games. -/
lemma SetScore.totalGames_ge_six (sc : SetScore) : 6 ≤ sc.totalGames := by cases sc <;> decide

/-- Every terminal set score has at most `13` total games (including a tiebreak). -/
lemma SetScore.totalGames_le_thirteen (sc : SetScore) : sc.totalGames ≤ 13 := by cases sc <;> decide

@[simp, grind =] lemma SetScore.firstGames_swapScore (sc : SetScore) :
    sc.swapScore.firstGames = sc.secondGames := by cases sc <;> rfl
@[simp, grind =] lemma SetScore.secondGames_swapScore (sc : SetScore) :
    sc.swapScore.secondGames = sc.firstGames := by cases sc <;> rfl
@[simp, grind =] lemma SetScore.swapScore_swapScore (sc : SetScore) :
    sc.swapScore.swapScore = sc := by cases sc <;> rfl
@[simp, grind =] lemma SetScore.totalGames_swapScore (sc : SetScore) :
    sc.swapScore.totalGames = sc.totalGames := by simp [SetScore.totalGames, add_comm]
@[simp, grind =] lemma SetScore.parity_swapScore (sc : SetScore) :
    sc.swapScore.parity = sc.parity := by simp [SetScore.parity]
@[simp, grind =] lemma SetScore.winner_swapScore (σ : Server) (sc : SetScore) :
    sc.swapScore.winner σ = (sc.winner σ).other := by cases σ <;> cases sc <;> decide
@[simp, grind =] lemma SetScore.winner_other (σ : Server) (sc : SetScore) :
    sc.winner σ.other = (sc.winner σ).other := by cases σ <;> cases sc <;> decide

/-- Swapping both the score and the initial server preserves the set winner. -/
lemma SetScore.winner_swapScore_other (σ : Server) (sc : SetScore) :
    sc.swapScore.winner σ.other = sc.winner σ := by simp

@[simp, grind =] lemma SetScore.margin_swapScore (σ : Server) (sc : SetScore) :
    sc.swapScore.margin σ = -sc.margin σ := by cases σ <;> cases sc <;> decide
@[simp, grind =] lemma SetScore.margin_other (σ : Server) (sc : SetScore) :
    sc.margin σ.other = -sc.margin σ := by cases σ <;> cases sc <;> decide

/-- Swapping both the score and the initial server preserves the game margin. -/
lemma SetScore.margin_swapScore_other (σ : Server) (sc : SetScore) :
    sc.swapScore.margin σ.other = sc.margin σ := by simp

/-- Swapping both the score and the initial server preserves each player's game count. -/
lemma SetScore.gamesOf_swapScore_other (σ p : Server) (sc : SetScore) :
    sc.swapScore.gamesOf σ.other p = sc.gamesOf σ p := by cases σ <;> cases p <;> cases sc <;> rfl

@[simp, grind =] lemma SetScore.nextServer_swapScore (σ : Server) (sc : SetScore) :
    sc.swapScore.nextServer σ = sc.nextServer σ := by simp [SetScore.nextServer]

end FiniteTypes

end Papers.arxiv_2605_04867

end
