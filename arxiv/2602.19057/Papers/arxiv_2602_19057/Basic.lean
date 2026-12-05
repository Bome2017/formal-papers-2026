module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Structural Analysis of
   Directional qLDPC Codes", arXiv:2602.19057 (v1), https://arxiv.org/abs/2602.19057. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSPermEquiv
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic

/-!
# Directional qLDPC Codes: Direction Words, Support Patterns, and Checkerboard Tori

Foundational definitions and geometric identities under standard Lean axioms for direction words,
route-to-offset support patterns, and balanced checkerboard tori, following Rowshan
(`arXiv:2602.19057v1`, Section II and Appendix A):

1. **Direction alphabet and words (`Dir`, `DirectionWord`)**: cardinal lattice steps
   `N = (0, 1)`, `E = (1, 0)`, `S = (0, -1)`, `W = (-1, 0)`, step negation, step sum parity,
   repeated-letter helpers, and benchmark/example direction words.
2. **Walk partial sums, route-to-offset formula, and support pattern**: running walk positions
   `walkPos W j`, total displacement `walkEndpoint W`, doubled midpoint offsets
   `routeOffset W j = walkPos W j + walkPos W (j + 1)`, the closed-form route-to-offset identity
   `routeOffset W j = (2 : ℤ) • walkPos W j + W[j].step`, odd coordinate-sum parity of every
   route offset, and the finite support pattern `supportPattern W ⊂ ℤ × ℤ` (verified on all five
   representative words).
3. **Checkerboard torus and Pauli layouts**: balanced data/ancilla bipartition `DataSite Lx Ly`
   and `AncillaSite Lx Ly` of `ZMod Lx × ZMod Ly` for even `Lx, Ly` (each of cardinality
   `(Lx * Ly) / 2`), modular parity lemmas on even `ZMod n`, row-major lexicographic bijection
   `dataSiteEquivFin`, and Pauli labelings `PauliType`, `TorusLayout`, and
   `rowAlternatingLayout`.

## Main declarations

* `Papers.arxiv_2602_19057.Dir`, `Papers.arxiv_2602_19057.Dir.step`,
  `Papers.arxiv_2602_19057.Dir.neg`, `Papers.arxiv_2602_19057.Dir.step_neg`,
  `Papers.arxiv_2602_19057.Dir.step_parity`, `Papers.arxiv_2602_19057.DirectionWord`,
  `Papers.arxiv_2602_19057.repeatDir`, `Papers.arxiv_2602_19057.wordNE2N`,
  `Papers.arxiv_2602_19057.wordNE3N`, `Papers.arxiv_2602_19057.wordN2E2N2`,
  `Papers.arxiv_2602_19057.wordN2E3N2`, `Papers.arxiv_2602_19057.wordNE2NE2N`,
  `Papers.arxiv_2602_19057.wordNESW`, `Papers.arxiv_2602_19057.wordNSE`,
  `Papers.arxiv_2602_19057.wordNEEN`, `Papers.arxiv_2602_19057.wordEENN`.
* `Papers.arxiv_2602_19057.walkPos`, `Papers.arxiv_2602_19057.walkEndpoint`,
  `Papers.arxiv_2602_19057.routeOffset`,
  `Papers.arxiv_2602_19057.routeOffset_eq_two_smul_add`,
  `Papers.arxiv_2602_19057.odd_routeOffset_sum`, `Papers.arxiv_2602_19057.routeOffsets`,
  `Papers.arxiv_2602_19057.supportPattern`,
  `Papers.arxiv_2602_19057.supportPattern_wordNE2N`,
  `Papers.arxiv_2602_19057.supportPattern_wordNE3N`,
  `Papers.arxiv_2602_19057.supportPattern_wordN2E2N2`,
  `Papers.arxiv_2602_19057.supportPattern_wordN2E3N2`,
  `Papers.arxiv_2602_19057.supportPattern_wordNE2NE2N`.
* `Papers.arxiv_2602_19057.TorusSite`, `Papers.arxiv_2602_19057.isDataSite`,
  `Papers.arxiv_2602_19057.isAncillaSite`, `Papers.arxiv_2602_19057.DataSite`,
  `Papers.arxiv_2602_19057.AncillaSite`, `Papers.arxiv_2602_19057.card_dataSite`,
  `Papers.arxiv_2602_19057.card_ancillaSite`, `Papers.arxiv_2602_19057.dataSiteEquivFin`,
  `Papers.arxiv_2602_19057.PauliType`, `Papers.arxiv_2602_19057.TorusLayout`,
  `Papers.arxiv_2602_19057.rowAlternatingLayout`.

## Source correspondence

* `_analys_dir_codes8.tex`.

## Formalization Notes

None in the direction-word, route-to-offset, and checkerboard-torus definitions.
-/

public section

namespace Papers.arxiv_2602_19057

open Finset

/-! ### Direction alphabet and words -/

/-- Cardinal step directions on the square lattice: North, East, South, West. -/
inductive Dir
  | N | E | S | W
  deriving DecidableEq, Repr

instance instFintypeDir : Fintype Dir where
  elems := {.N, .E, .S, .W}
  complete d := by cases d <;> simp

namespace Dir

/-- Integer lattice displacement vector `(dx, dy)` associated with a cardinal direction. -/
@[expose]
def step : Dir → ℤ × ℤ
  | .N => (0, 1)
  | .E => (1, 0)
  | .S => (0, -1)
  | .W => (-1, 0)

@[simp, grind =] theorem step_N : N.step = (0, 1) := rfl
@[simp, grind =] theorem step_E : E.step = (1, 0) := rfl
@[simp, grind =] theorem step_S : S.step = (0, -1) := rfl
@[simp, grind =] theorem step_W : W.step = (-1, 0) := rfl

/-- Distinct cardinal directions map to distinct integer step vectors. -/
theorem step_injective : Function.Injective step := by
  intro a b h; cases a <;> cases b <;> simp_all

/-- Opposite cardinal direction (`N ↔ S`, `E ↔ W`). -/
@[expose]
def neg : Dir → Dir
  | .N => .S
  | .E => .W
  | .S => .N
  | .W => .E

@[simp, grind =] theorem neg_N : N.neg = S := rfl
@[simp, grind =] theorem neg_E : E.neg = W := rfl
@[simp, grind =] theorem neg_S : S.neg = N := rfl
@[simp, grind =] theorem neg_W : W.neg = E := rfl

@[simp, grind =]
theorem neg_neg (d : Dir) : d.neg.neg = d := by cases d <;> rfl

/-- Negating a cardinal direction negates its integer lattice step vector. -/
@[simp, grind =]
theorem step_neg (d : Dir) : d.neg.step = -d.step := by cases d <;> rfl

/-- Every cardinal step changes the coordinate sum `x + y` by `1` modulo `2`. -/
theorem step_parity (d : Dir) : (d.step.1 + d.step.2) % 2 = 1 := by cases d <;> decide

/-- Every cardinal step has odd coordinate sum `dx + dy`. -/
theorem odd_step_sum (d : Dir) : Odd (d.step.1 + d.step.2) := Int.odd_iff.mpr (step_parity d)

end Dir

/-- A direction word is a finite list of cardinal steps. -/
abbrev DirectionWord := List Dir

/-- Repeats a cardinal direction `n` times. -/
@[expose]
def repeatDir (d : Dir) (n : ℕ) : DirectionWord := List.replicate n d

theorem repeatDir_def (d : Dir) (n : ℕ) : repeatDir d n = List.replicate n d := rfl

@[simp, grind =] theorem repeatDir_zero (d : Dir) : repeatDir d 0 = [] := rfl
@[simp, grind =] theorem repeatDir_succ (d : Dir) (n : ℕ) :
    repeatDir d (n + 1) = d :: repeatDir d n := rfl
@[simp, grind =] theorem length_repeatDir (d : Dir) (n : ℕ) :
    (repeatDir d n).length = n := List.length_replicate

/-- Benchmark direction word `NE^2N = [N, E, E, N]`. -/
@[expose] def wordNE2N : DirectionWord := [.N, .E, .E, .N]

/-- Benchmark direction word `NE^3N = [N, E, E, E, N]`. -/
@[expose] def wordNE3N : DirectionWord := [.N, .E, .E, .E, .N]

/-- Benchmark direction word `N^2E^2N^2 = [N, N, E, E, N, N]`. -/
@[expose] def wordN2E2N2 : DirectionWord := [.N, .N, .E, .E, .N, .N]

/-- Benchmark direction word `N^2E^3N^2 = [N, N, E, E, E, N, N]`. -/
@[expose] def wordN2E3N2 : DirectionWord := [.N, .N, .E, .E, .E, .N, .N]

/-- Case-study direction word `NE^2NE^2N = [N, E, E, N, E, E, N]`. -/
@[expose] def wordNE2NE2N : DirectionWord := [.N, .E, .E, .N, .E, .E, .N]

/-- Closed length-4 walk `NESW = [N, E, S, W]`. -/
@[expose] def wordNESW : DirectionWord := [.N, .E, .S, .W]

/-- Backtracking length-3 walk `NSE = [N, S, E]`. -/
@[expose] def wordNSE : DirectionWord := [.N, .S, .E]

/-- Expanded four-letter word `NEEN = [N, E, E, N]`. -/
@[expose] def wordNEEN : DirectionWord := [.N, .E, .E, .N]

/-- Cyclic shift `EENN = [E, E, N, N]` of `NEEN`. -/
@[expose] def wordEENN : DirectionWord := [.E, .E, .N, .N]

theorem wordNEEN_eq_wordNE2N : wordNEEN = wordNE2N := rfl

/-! ### Walk partial sums, route-to-offset formula, and support pattern -/

/-- Running walk position `S_j = ∑_{t < j} d_t` in `ℤ × ℤ` after `j` steps from the origin. -/
@[expose]
def walkPos (W : DirectionWord) (j : ℕ) : ℤ × ℤ := ((W.take j).map Dir.step).sum

theorem walkPos_def (W : DirectionWord) (j : ℕ) :
    walkPos W j = ((W.take j).map Dir.step).sum := rfl

@[simp, grind =]
theorem walkPos_zero (W : DirectionWord) : walkPos W 0 = (0, 0) := rfl

@[simp, grind =]
theorem walkPos_succ (W : DirectionWord) {j : ℕ} (hj : j < W.length) :
    walkPos W (j + 1) = walkPos W j + W[j].step := by
  simp only [walkPos, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
    add_zero]

/-- Total walk displacement `S_w = ∑_{t < w} d_t` of a direction word `W`. -/
@[expose]
def walkEndpoint (W : DirectionWord) : ℤ × ℤ := (W.map Dir.step).sum

theorem walkEndpoint_def (W : DirectionWord) : walkEndpoint W = (W.map Dir.step).sum := rfl

@[simp, grind =]
theorem walkPos_length (W : DirectionWord) : walkPos W W.length = walkEndpoint W := by
  simp [walkPos, walkEndpoint]

/-- Doubled midpoint route offset `Q_{j+1} = S_j + S_{j+1}` (0-indexed at step `j`). -/
@[expose]
def routeOffset (W : DirectionWord) (j : ℕ) : ℤ × ℤ := walkPos W j + walkPos W (j + 1)

theorem routeOffset_def (W : DirectionWord) (j : ℕ) :
    routeOffset W j = walkPos W j + walkPos W (j + 1) := rfl

/-- Closed-form route-to-offset formula: `Q_{j+1} = 2 • S_j + d_{j+1}`. -/
theorem routeOffset_eq_two_smul_add (W : DirectionWord) {j : ℕ} (hj : j < W.length) :
    routeOffset W j = (2 : ℤ) • walkPos W j + W[j].step := by
  rw [routeOffset_def, walkPos_succ W hj, two_smul, add_assoc]

theorem routeOffset_fst (W : DirectionWord) {j : ℕ} (hj : j < W.length) :
    (routeOffset W j).1 = 2 * (walkPos W j).1 + W[j].step.1 := by
  rw [routeOffset_eq_two_smul_add W hj]; simp [zsmul_eq_mul]

theorem routeOffset_snd (W : DirectionWord) {j : ℕ} (hj : j < W.length) :
    (routeOffset W j).2 = 2 * (walkPos W j).2 + W[j].step.2 := by
  rw [routeOffset_eq_two_smul_add W hj]; simp [zsmul_eq_mul]

/-- Every route offset `Q_{j+1}` has odd coordinate sum `x + y`. -/
theorem odd_routeOffset_sum (W : DirectionWord) {j : ℕ} (hj : j < W.length) :
    Odd ((routeOffset W j).1 + (routeOffset W j).2) := by
  have hsum : (routeOffset W j).1 + (routeOffset W j).2 =
      2 * ((walkPos W j).1 + (walkPos W j).2) + (W[j].step.1 + W[j].step.2) := by
    rw [routeOffset_fst W hj, routeOffset_snd W hj]; ring
  rw [hsum]
  exact (even_two_mul _).add_odd (Dir.odd_step_sum W[j])

/-- Ordered list `[Q_1, ..., Q_w]` of route offsets of `W`. -/
@[expose]
def routeOffsets (W : DirectionWord) : List (ℤ × ℤ) := (List.range W.length).map (routeOffset W)

theorem routeOffsets_def (W : DirectionWord) :
    routeOffsets W = (List.range W.length).map (routeOffset W) := rfl

@[simp, grind =]
theorem length_routeOffsets (W : DirectionWord) : (routeOffsets W).length = W.length := by
  simp [routeOffsets]

@[simp, grind =]
theorem mem_routeOffsets_iff {W : DirectionWord} {q : ℤ × ℤ} :
    q ∈ routeOffsets W ↔ ∃ j : ℕ, ∃ (_ : j < W.length), routeOffset W j = q := by
  simp [routeOffsets]

/-- Finite support pattern `P(W) = {Q_1, ..., Q_w} ⊂ ℤ × ℤ` generated by `W`. -/
@[expose]
def supportPattern (W : DirectionWord) : Finset (ℤ × ℤ) := (routeOffsets W).toFinset

theorem supportPattern_def (W : DirectionWord) :
    supportPattern W = (routeOffsets W).toFinset := rfl

@[simp, grind =]
theorem mem_supportPattern_iff {W : DirectionWord} {q : ℤ × ℤ} :
    q ∈ supportPattern W ↔ ∃ j : ℕ, ∃ (_ : j < W.length), routeOffset W j = q := by
  simp [supportPattern]

/-- The support pattern cardinality is bounded above by the word length. -/
theorem card_supportPattern_le (W : DirectionWord) :
    (supportPattern W).card ≤ W.length :=
  (List.toFinset_card_le (routeOffsets W)).trans_eq (length_routeOffsets W)

/-- Every element of `supportPattern W` has odd coordinate sum `x + y`. -/
theorem odd_sum_of_mem_supportPattern {W : DirectionWord} {q : ℤ × ℤ}
    (hq : q ∈ supportPattern W) : Odd (q.1 + q.2) := by
  obtain ⟨j, hj, rfl⟩ := mem_supportPattern_iff.mp hq
  exact odd_routeOffset_sum W hj

/-- Support pattern of `NE^2N`. -/
theorem supportPattern_wordNE2N :
    supportPattern wordNE2N = {(0, 1), (1, 2), (3, 2), (4, 3)} := by decide

/-- Support pattern of `NE^3N`. -/
theorem supportPattern_wordNE3N :
    supportPattern wordNE3N = {(0, 1), (1, 2), (3, 2), (5, 2), (6, 3)} := by decide

/-- Support pattern of `N^2E^2N^2`. -/
theorem supportPattern_wordN2E2N2 :
    supportPattern wordN2E2N2 = {(0, 1), (0, 3), (1, 4), (3, 4), (4, 5), (4, 7)} := by decide

/-- Support pattern of `N^2E^3N^2`. -/
theorem supportPattern_wordN2E3N2 :
    supportPattern wordN2E3N2 =
      {(0, 1), (0, 3), (1, 4), (3, 4), (5, 4), (6, 5), (6, 7)} := by decide

/-- Support pattern of the case-study word `NE^2NE^2N`. -/
theorem supportPattern_wordNE2NE2N :
    supportPattern wordNE2NE2N =
      {(0, 1), (1, 2), (3, 2), (4, 3), (5, 4), (7, 4), (8, 5)} := by decide

/-! ### Checkerboard torus, layouts, and directional CSS codes -/

/-- Site `(x, y)` on the discrete rectangular torus `ZMod Lx × ZMod Ly`. -/
abbrev TorusSite (Lx Ly : ℕ) := ZMod Lx × ZMod Ly

/-- Data-qubit sublattice predicate: `x + y` is even. -/
@[expose]
def isDataSite {Lx Ly : ℕ} (p : TorusSite Lx Ly) : Prop := Even (p.1.val + p.2.val)

/-- Ancilla sublattice predicate: `x + y` is odd. -/
@[expose]
def isAncillaSite {Lx Ly : ℕ} (p : TorusSite Lx Ly) : Prop := Odd (p.1.val + p.2.val)

theorem isDataSite_def {Lx Ly : ℕ} (p : TorusSite Lx Ly) :
    isDataSite p ↔ Even (p.1.val + p.2.val) := Iff.rfl

theorem isAncillaSite_def {Lx Ly : ℕ} (p : TorusSite Lx Ly) :
    isAncillaSite p ↔ Odd (p.1.val + p.2.val) := Iff.rfl

instance instDecidablePredIsDataSite (Lx Ly : ℕ) :
    DecidablePred (isDataSite (Lx := Lx) (Ly := Ly)) :=
  fun p ↦ decidable_of_iff ((p.1.val + p.2.val) % 2 = 0) Nat.even_iff.symm

instance instDecidablePredIsAncillaSite (Lx Ly : ℕ) :
    DecidablePred (isAncillaSite (Lx := Lx) (Ly := Ly)) :=
  fun p ↦ decidable_of_iff ((p.1.val + p.2.val) % 2 = 1) Nat.odd_iff.symm

@[simp]
theorem not_isDataSite_iff_isAncillaSite {Lx Ly : ℕ} (p : TorusSite Lx Ly) :
    ¬ isDataSite p ↔ isAncillaSite p := Nat.not_even_iff_odd

@[simp]
theorem not_isAncillaSite_iff_isDataSite {Lx Ly : ℕ} (p : TorusSite Lx Ly) :
    ¬ isAncillaSite p ↔ isDataSite p := Nat.not_odd_iff_even

theorem isDataSite_or_isAncillaSite {Lx Ly : ℕ} (p : TorusSite Lx Ly) :
    isDataSite p ∨ isAncillaSite p := Nat.even_or_odd _

theorem not_isDataSite_and_isAncillaSite {Lx Ly : ℕ} (p : TorusSite Lx Ly) :
    ¬ (isDataSite p ∧ isAncillaSite p) :=
  fun ⟨h1, h2⟩ ↦ (Nat.not_even_iff_odd.mpr h2) h1

/-- Data-qubit sites on `ZMod Lx × ZMod Ly`. -/
abbrev DataSite (Lx Ly : ℕ) := {p : TorusSite Lx Ly // isDataSite p}

/-- Ancilla sites on `ZMod Lx × ZMod Ly`. -/
abbrev AncillaSite (Lx Ly : ℕ) := {p : TorusSite Lx Ly // isAncillaSite p}

/-- On `ZMod n` for even `n ≠ 0`, the canonical representative `.val` of `(z : ZMod n)` preserves
parity modulo `2`. -/
theorem zmod_val_intCast_mod_two {n : ℕ} [NeZero n] (hn : Even n) (z : ℤ) :
    ((z : ZMod n).val : ℤ) % 2 = z % 2 := by
  have hn0 : n ≠ 0 := NeZero.ne n
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hn
  have : NeZero (2 * k) := ⟨hn0⟩
  have hcast : (((z : ZMod (2 * k)).val : ℕ) : ℤ) ≡ z [ZMOD ((2 * k : ℕ) : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hcast
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at ht; omega

/-- On `ZMod n` for even `n ≠ 0`, addition preserves `.val % 2`. -/
theorem zmod_val_add_mod_two {n : ℕ} [NeZero n] (hn : Even n) (x y : ZMod n) :
    (x + y).val % 2 = (x.val + y.val) % 2 := by
  have hn0 : n ≠ 0 := NeZero.ne n
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hn
  have : NeZero (2 * k) := ⟨hn0⟩
  have hcast : (((x + y).val : ℕ) : ℤ) ≡ ((x.val + y.val : ℕ) : ℤ) [ZMOD ((2 * k : ℕ) : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast, Nat.cast_add,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hcast
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at ht; omega

/-- On `ZMod n` for even `n ≠ 0`, `(1 : ZMod n).val` is odd. -/
theorem zmod_val_one_mod_two {n : ℕ} [NeZero n] (hn : Even n) : (1 : ZMod n).val % 2 = 1 := by
  have h := zmod_val_intCast_mod_two hn 1
  rw [Int.cast_one] at h
  omega

/-- On `ZMod n` for even `n ≠ 0`, `(x - y).val % 2 = (x.val + y.val) % 2`. -/
theorem zmod_val_sub_mod_two {n : ℕ} [NeZero n] (hn : Even n) (x y : ZMod n) :
    (x - y).val % 2 = (x.val + y.val) % 2 := by
  have h := zmod_val_add_mod_two hn (x - y) y
  rw [sub_add_cancel] at h
  omega

private def shiftSiteX (Lx Ly : ℕ) [NeZero Lx] (hLx : Even Lx)
    (d : DataSite Lx Ly) : AncillaSite Lx Ly :=
  ⟨(d.1.1 + 1, d.1.2), by
    rw [isAncillaSite_def]
    dsimp only
    rw [Nat.odd_iff]
    have hd := Nat.even_iff.mp d.2
    have h1 := zmod_val_add_mod_two hLx d.1.1 1
    have h2 := zmod_val_one_mod_two hLx
    omega⟩

private lemma shiftSiteX_injective (Lx Ly : ℕ) [NeZero Lx] (hLx : Even Lx) :
    Function.Injective (shiftSiteX Lx Ly hLx) := by
  intro a b h; ext
  · exact add_right_cancel (congrArg (fun p : AncillaSite Lx Ly ↦ p.1.1) h)
  · exact congrArg (fun p : AncillaSite Lx Ly ↦ p.1.2) h

private def shiftSiteY (Lx Ly : ℕ) [NeZero Ly] (hLy : Even Ly)
    (a : AncillaSite Lx Ly) : DataSite Lx Ly :=
  ⟨(a.1.1, a.1.2 + 1), by
    rw [isDataSite_def]
    dsimp only
    rw [Nat.even_iff]
    have ha := Nat.odd_iff.mp a.2
    have h1 := zmod_val_add_mod_two hLy a.1.2 1
    have h2 := zmod_val_one_mod_two hLy
    omega⟩

private lemma shiftSiteY_injective (Lx Ly : ℕ) [NeZero Ly] (hLy : Even Ly) :
    Function.Injective (shiftSiteY Lx Ly hLy) := by
  intro a b h; ext
  · exact congrArg (fun p : DataSite Lx Ly ↦ p.1.1) h
  · exact add_right_cancel (congrArg (fun p : DataSite Lx Ly ↦ p.1.2) h)

/-- On an even-dimension torus `ZMod Lx × ZMod Ly`, the data sublattice has cardinality
`(Lx * Ly) / 2`. -/
theorem card_dataSite (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly) :
    Fintype.card (DataSite Lx Ly) = (Lx * Ly) / 2 := by
  have hle₁ := Fintype.card_le_of_injective _ (shiftSiteX_injective Lx Ly hLx)
  have hle₂ := Fintype.card_le_of_injective _ (shiftSiteY_injective Lx Ly hLy)
  have hsum : Fintype.card (DataSite Lx Ly) + Fintype.card (AncillaSite Lx Ly) = Lx * Ly := by
    have hc := Fintype.card_subtype_compl (isDataSite (Lx := Lx) (Ly := Ly))
    have heq : Fintype.card {p : TorusSite Lx Ly // ¬ isDataSite p} =
        Fintype.card (AncillaSite Lx Ly) :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦ not_isDataSite_iff_isAncillaSite p)
    have hle_tot : Fintype.card (DataSite Lx Ly) ≤ Lx * Ly := by
      simpa [Fintype.card_prod, ZMod.card] using
        Fintype.card_subtype_le (isDataSite (Lx := Lx) (Ly := Ly))
    change Fintype.card {p : TorusSite Lx Ly // ¬ isDataSite p} =
      Fintype.card (TorusSite Lx Ly) - Fintype.card (DataSite Lx Ly) at hc
    rw [heq, Fintype.card_prod, ZMod.card, ZMod.card] at hc
    omega
  obtain ⟨mx, hmx⟩ := even_iff_exists_two_mul.mp hLx
  have hev : Lx * Ly = 2 * (mx * Ly) := by rw [hmx]; ring
  omega

/-- On an even-dimension torus `ZMod Lx × ZMod Ly`, the ancilla sublattice has cardinality
`(Lx * Ly) / 2`. -/
theorem card_ancillaSite (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly) :
    Fintype.card (AncillaSite Lx Ly) = (Lx * Ly) / 2 := by
  have hle₁ := Fintype.card_le_of_injective _ (shiftSiteX_injective Lx Ly hLx)
  have hle₂ := Fintype.card_le_of_injective _ (shiftSiteY_injective Lx Ly hLy)
  have hdata := card_dataSite Lx Ly hLx hLy; omega

theorem card_dataSite_two_mul (mx my : ℕ) [NeZero mx] [NeZero my] :
    Fintype.card (DataSite (2 * mx) (2 * my)) = 2 * mx * my := by
  rw [card_dataSite (2 * mx) (2 * my) (even_two_mul mx) (even_two_mul my)]
  have hmul : 2 * mx * (2 * my) = 2 * (2 * mx * my) := by ring
  rw [hmul, Nat.mul_div_right _ (by decide)]

theorem card_ancillaSite_two_mul (mx my : ℕ) [NeZero mx] [NeZero my] :
    Fintype.card (AncillaSite (2 * mx) (2 * my)) = 2 * mx * my := by
  rw [card_ancillaSite (2 * mx) (2 * my) (even_two_mul mx) (even_two_mul my)]
  have hmul : 2 * mx * (2 * my) = 2 * (2 * mx * my) := by ring
  rw [hmul, Nat.mul_div_right _ (by decide)]

/-- Row-major lexicographic index of a data site `d : DataSite Lx Ly` (increasing `y`, then
increasing `x`, skipping ancilla sites). -/
@[expose]
def dataSiteIndex (Lx : ℕ) {Ly : ℕ} (d : DataSite Lx Ly) : ℕ :=
  d.1.2.val * (Lx / 2) + d.1.1.val / 2

theorem dataSiteIndex_def (Lx : ℕ) {Ly : ℕ} (d : DataSite Lx Ly) :
    dataSiteIndex Lx d = d.1.2.val * (Lx / 2) + d.1.1.val / 2 := rfl

theorem dataSiteIndex_lt (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx)
    (d : DataSite Lx Ly) : dataSiteIndex Lx d < (Lx * Ly) / 2 := by
  obtain ⟨mx, hmx⟩ := even_iff_exists_two_mul.mp hLx
  have hLx_ne : Lx ≠ 0 := NeZero.ne Lx
  have hx : d.1.1.val < Lx := ZMod.val_lt d.1.1
  have hy : d.1.2.val < Ly := ZMod.val_lt d.1.2
  have hdivx : d.1.1.val / 2 < mx := by omega
  have hdivLx : Lx / 2 = mx := by omega
  have hdivtot : (Lx * Ly) / 2 = Ly * mx := by
    have : Lx * Ly = 2 * (Ly * mx) := by rw [hmx]; ring
    omega
  rw [dataSiteIndex_def, hdivLx, hdivtot]
  calc d.1.2.val * mx + d.1.1.val / 2
      < d.1.2.val * mx + mx := Nat.add_lt_add_left hdivx _
    _ = (d.1.2.val + 1) * mx := by ring
    _ ≤ Ly * mx := Nat.mul_le_mul_right mx hy

/-- Explicit row-major lexicographic bijection `DataSite Lx Ly ≃ Fin ((Lx * Ly) / 2)` for even
torus dimensions `Lx, Ly`. -/
def dataSiteEquivFin (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (_hLy : Even Ly) :
    DataSite Lx Ly ≃ Fin ((Lx * Ly) / 2) where
  toFun d := ⟨dataSiteIndex Lx d, dataSiteIndex_lt Lx Ly hLx d⟩
  invFun k :=
    let mx := Lx / 2
    let y := k.1 / mx
    let x := 2 * (k.1 % mx) + y % 2
    ⟨((x : ZMod Lx), (y : ZMod Ly)), by
      obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp hLx
      have hLx_ne : Lx ≠ 0 := NeZero.ne Lx
      have hmx_eq : mx = m := by dsimp [mx]; omega
      have hmx_pos : 0 < mx := by omega
      have htot : (Lx * Ly) / 2 = mx * Ly := by
        have : Lx * Ly = 2 * (mx * Ly) := by rw [hm, hmx_eq]; ring
        omega
      have hk : k.1 < mx * Ly := lt_of_lt_of_eq k.2 htot
      have hy : y < Ly := Nat.div_lt_of_lt_mul hk
      have hq : k.1 % mx < mx := Nat.mod_lt _ hmx_pos
      have hx : x < Lx := by dsimp [x]; omega
      rw [isDataSite_def]
      dsimp only
      rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy, Nat.even_iff]
      dsimp [x]
      omega⟩
  left_inv d := by
    obtain ⟨mx, hmx⟩ := even_iff_exists_two_mul.mp hLx
    have hLx_ne : Lx ≠ 0 := NeZero.ne Lx
    have hmx_eq : Lx / 2 = mx := by omega
    have hmx_pos : 0 < mx := by omega
    have hdivx : d.1.1.val / 2 < mx := by have := ZMod.val_lt d.1.1; omega
    have hdiv : dataSiteIndex Lx d / (Lx / 2) = d.1.2.val := by
      rw [dataSiteIndex_def, hmx_eq, add_comm, Nat.add_mul_div_right _ _ hmx_pos,
        Nat.div_eq_of_lt hdivx, zero_add]
    have hmod : dataSiteIndex Lx d % (Lx / 2) = d.1.1.val / 2 := by
      rw [dataSiteIndex_def, hmx_eq, add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hdivx]
    have hd := Nat.even_iff.mp d.2
    have hx_eq : 2 * (dataSiteIndex Lx d % (Lx / 2)) +
        (dataSiteIndex Lx d / (Lx / 2)) % 2 = d.1.1.val := by rw [hdiv, hmod]; omega
    ext
    · dsimp only; rw [hx_eq, ZMod.natCast_zmod_val]
    · dsimp only; rw [hdiv, ZMod.natCast_zmod_val]
  right_inv k := by
    obtain ⟨mx, hmx⟩ := even_iff_exists_two_mul.mp hLx
    have hLx_ne : Lx ≠ 0 := NeZero.ne Lx
    have hmx_eq : Lx / 2 = mx := by omega
    have hmx_pos : 0 < mx := by omega
    have htot : (Lx * Ly) / 2 = mx * Ly := by
      have : Lx * Ly = 2 * (mx * Ly) := by rw [hmx]; ring
      omega
    have hk : k.1 < mx * Ly := lt_of_lt_of_eq k.2 htot
    have hy : k.1 / (Lx / 2) < Ly := by
      rw [hmx_eq]; exact Nat.div_lt_of_lt_mul hk
    have hq : k.1 % (Lx / 2) < mx := by rw [hmx_eq]; exact Nat.mod_lt _ hmx_pos
    have hx : 2 * (k.1 % (Lx / 2)) + (k.1 / (Lx / 2)) % 2 < Lx := by omega
    ext
    dsimp only [dataSiteIndex]
    rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy]
    have hhalf : (2 * (k.1 % (Lx / 2)) + (k.1 / (Lx / 2)) % 2) / 2 = k.1 % (Lx / 2) := by omega
    rw [hhalf, Nat.div_add_mod']

/-- Pauli check type assigned to an ancilla site in a CSS torus layout. -/
inductive PauliType
  | X | Z
  deriving DecidableEq, Repr

instance instFintypePauliType : Fintype PauliType where
  elems := {.X, .Z}
  complete p := by cases p <;> simp

namespace PauliType

/-- Swaps `PauliType.X` and `PauliType.Z`. -/
@[expose]
def swap : PauliType → PauliType
  | .X => .Z
  | .Z => .X

@[simp, grind =] theorem swap_X : X.swap = Z := rfl
@[simp, grind =] theorem swap_Z : Z.swap = X := rfl
@[simp, grind =] theorem swap_swap (p : PauliType) : p.swap.swap = p := by cases p <;> rfl

theorem ne_X_iff_eq_Z (p : PauliType) : p ≠ X ↔ p = Z := by cases p <;> simp
theorem ne_Z_iff_eq_X (p : PauliType) : p ≠ Z ↔ p = X := by cases p <;> simp

end PauliType

/-- A layout assigns `PauliType.X` or `PauliType.Z` to each ancilla site on `ZMod Lx × ZMod Ly`. -/
abbrev TorusLayout (Lx Ly : ℕ) := AncillaSite Lx Ly → PauliType

/-- Row-alternating layout: ancillas in even-`y` rows measure `X`, and ancillas in odd-`y` rows
measure `Z`. -/
@[expose]
def rowAlternatingLayout (Lx Ly : ℕ) : TorusLayout Lx Ly :=
  fun a ↦ if Even a.1.2.val then PauliType.X else PauliType.Z

theorem rowAlternatingLayout_def (Lx Ly : ℕ) :
    rowAlternatingLayout Lx Ly =
      fun a ↦ if Even a.1.2.val then PauliType.X else PauliType.Z := rfl

@[simp, grind =]
theorem rowAlternatingLayout_apply (Lx Ly : ℕ) (a : AncillaSite Lx Ly) :
    rowAlternatingLayout Lx Ly a = if Even a.1.2.val then PauliType.X else PauliType.Z := rfl

theorem rowAlternatingLayout_eq_X_iff (Lx Ly : ℕ) (a : AncillaSite Lx Ly) :
    rowAlternatingLayout Lx Ly a = PauliType.X ↔ Even a.1.2.val := by
  by_cases h : Even a.1.2.val <;> simp [h]

theorem rowAlternatingLayout_eq_Z_iff (Lx Ly : ℕ) (a : AncillaSite Lx Ly) :
    rowAlternatingLayout Lx Ly a = PauliType.Z ↔ Odd a.1.2.val := by
  rw [← Nat.not_even_iff_odd]
  by_cases h : Even a.1.2.val <;> simp [h]


end Papers.arxiv_2602_19057
