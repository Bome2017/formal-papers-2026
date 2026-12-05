module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Equi, Md Rabiul Islam Khan, Veli
   Mäkinen, "Quantum Pattern Matching in Generalised Degenerate Strings", arXiv:2603.16297,
   https://arxiv.org/abs/2603.16297. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Infix
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Generalised Degenerate Strings and Pattern Matching Definitions

Core definitions for `arXiv:2603.16297` (*Quantum Pattern Matching in Generalised Degenerate
Strings*, Massimo Equi, Md Rabiul Islam Khan, Veli Mäkinen), covering Section 2.1 (Generalised
Degenerate Strings, Problem 1 `\label{problem:smgd}`), Section 3 (oracle functions `f₁`, `f₂`,
`f₃`), and Section 4 (Subroutine 1 `\label{algo:variable-updates}`).

## Main definitions

* `GDSegmentShape`, `GDShape`: structural dimensions `(k_i, |T[i]|)` of a generalised degenerate
  string, independent of character contents.
* `GDSegment`, `GDString`: generalised degenerate strings `T[0..n-1]` over an arbitrary alphabet
  `α` with positive segment widths `k_i > 0` and positive segment cardinalities `|T[i]| > 0`.
* `GDString.width`, `GDString.size`, `GDString.prefixWidth`, `GDString.language`: width `W`,
  total character size `N`, cumulative prefix widths, and realized language of a GD string.
* `HasMatchAt`, `HasMatch`, `HasInSegmentMatch`, `HasCrossSegmentMatch`: Problem 1 (`SMGD`) match
  predicates, proved equivalent for non-empty patterns (`hasMatch_iff_inSegment_or_crossSegment`,
  `hasMatch_iff_exists_language_infix`).
* `f1Oracle`, `extPred`, `smPred`, `pmPred`, `ThreadState`, `initThreadState`, `threadStep`,
  `runThreadsPrefix`, `runThreads`: classical thread dynamics and Subroutine 1 updates.
-/

public section

namespace Papers.arxiv_2603_16297

open Finset

universe u

/-! ### Structural shapes and Generalised Degenerate Strings -/

/-- Structural dimensions of a single segment `T[i]` of a generalised degenerate string: a common
positive string length `width = k_i > 0` and a positive number of strings `card = |T[i]| > 0`. -/
@[ext]
structure GDSegmentShape where
  /-- Common length `k_i` of every string in the segment. -/
  width : ℕ
  /-- Number of strings `|T[i]|` in the segment. -/
  card : ℕ
  /-- Every segment string has positive length (`k_i > 0`). -/
  width_pos : 0 < width
  /-- Every segment is non-empty (`|T[i]| > 0`). -/
  card_pos : 0 < card

/-- Structural shape of a generalised degenerate string: the number of segments `n` together with
the width `k_i` and cardinality `|T[i]|` of each segment `i`. -/
@[ext]
structure GDShape where
  /-- Number of segments `n`. -/
  numSegments : ℕ
  /-- Structural dimensions of each segment. -/
  seg : Fin numSegments → GDSegmentShape

namespace GDShape

/-- Total width `W = ∑ i, k_i` of a GD shape. -/
@[expose] def width (sh : GDShape) : ℕ :=
  ∑ i : Fin sh.numSegments, (sh.seg i).width

/-- Total character size `N = ∑ i, |T[i]| * k_i` of a GD shape. -/
@[expose] def size (sh : GDShape) : ℕ :=
  ∑ i : Fin sh.numSegments, (sh.seg i).card * (sh.seg i).width

theorem size_eq_sum (sh : GDShape) :
    sh.size = ∑ i : Fin sh.numSegments, (sh.seg i).card * (sh.seg i).width := rfl

/-- Cumulative width `∑_{i < r} k_i` of the first `r` segments of `sh`. -/
@[expose] def prefixWidth (sh : GDShape) (r : ℕ) : ℕ :=
  ∑ i ∈ univ.filter (fun i : Fin sh.numSegments => i.val < r), (sh.seg i).width

@[simp]
theorem prefixWidth_zero (sh : GDShape) : sh.prefixWidth 0 = 0 := by
  simp [prefixWidth]

theorem prefixWidth_of_ge (sh : GDShape) {r : ℕ} (hr : sh.numSegments ≤ r) :
    sh.prefixWidth r = sh.width := by
  unfold prefixWidth width
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, iff_true]
  exact lt_of_lt_of_le i.isLt hr

@[simp]
theorem prefixWidth_numSegments (sh : GDShape) : sh.prefixWidth sh.numSegments = sh.width :=
  sh.prefixWidth_of_ge le_rfl

theorem prefixWidth_succ (sh : GDShape) (i : Fin sh.numSegments) :
    sh.prefixWidth (i.val + 1) = sh.prefixWidth i.val + (sh.seg i).width := by
  unfold prefixWidth
  have hdisj :
      univ.filter (fun j : Fin sh.numSegments => j.val < i.val + 1) =
        insert i (univ.filter (fun j : Fin sh.numSegments => j.val < i.val)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  have hni : i ∉ univ.filter (fun j : Fin sh.numSegments => j.val < i.val) := by
    simp
  rw [hdisj, sum_insert hni, add_comm]

theorem prefixWidth_mono (sh : GDShape) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    sh.prefixWidth r₁ ≤ sh.prefixWidth r₂ := by
  unfold prefixWidth
  refine Finset.sum_le_sum_of_subset ?_
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact lt_of_lt_of_le hj h

theorem prefixWidth_le_width (sh : GDShape) (r : ℕ) : sh.prefixWidth r ≤ sh.width := by
  rcases le_or_gt r sh.numSegments with h | h
  · exact (sh.prefixWidth_mono h).trans_eq sh.prefixWidth_numSegments
  · exact (sh.prefixWidth_of_ge h.le).le

theorem prefixWidth_strictMono (sh : GDShape) {r₁ r₂ : ℕ} (h : r₁ < r₂)
    (hr₂ : r₂ ≤ sh.numSegments) : sh.prefixWidth r₁ < sh.prefixWidth r₂ := by
  have h1 : sh.prefixWidth (r₁ + 1) ≤ sh.prefixWidth r₂ := sh.prefixWidth_mono h
  have hlt : r₁ < sh.numSegments := lt_of_lt_of_le h hr₂
  have h2 : sh.prefixWidth (r₁ + 1) = sh.prefixWidth r₁ + (sh.seg ⟨r₁, hlt⟩).width :=
    sh.prefixWidth_succ ⟨r₁, hlt⟩
  have hpos := (sh.seg ⟨r₁, hlt⟩).width_pos
  omega

theorem numSegments_le_width (sh : GDShape) : sh.numSegments ≤ sh.width := by
  calc
    sh.numSegments = ∑ _i : Fin sh.numSegments, 1 := by simp
    _ ≤ ∑ i : Fin sh.numSegments, (sh.seg i).width :=
      Finset.sum_le_sum fun i _ => (sh.seg i).width_pos
    _ = sh.width := rfl

theorem width_le_size (sh : GDShape) : sh.width ≤ sh.size := by
  refine Finset.sum_le_sum fun i _ => ?_
  have hc : 1 ≤ (sh.seg i).card := (sh.seg i).card_pos
  simpa using Nat.mul_le_mul_right (sh.seg i).width hc

theorem numSegments_le_size (sh : GDShape) : sh.numSegments ≤ sh.size :=
  sh.numSegments_le_width.trans sh.width_le_size

theorem size_pos (sh : GDShape) (hn : 0 < sh.numSegments) : 0 < sh.size :=
  lt_of_lt_of_le hn sh.numSegments_le_size

theorem width_pos (sh : GDShape) (hn : 0 < sh.numSegments) : 0 < sh.width :=
  lt_of_lt_of_le hn sh.numSegments_le_width

/-- Locate the unique segment index `i` containing 0-indexed column `col < sh.width`. -/
private def findSegAux (sh : GDShape) (col : ℕ) :
    ∀ k : ℕ, k ≤ sh.numSegments → col < sh.prefixWidth k → Fin sh.numSegments
  | 0, _, h => by simp at h
  | k + 1, hk, h =>
    if hlt : col < sh.prefixWidth k then
      findSegAux sh col k (Nat.le_of_succ_le hk) hlt
    else
      ⟨k, hk⟩

private theorem findSegAux_spec (sh : GDShape) (col : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ sh.numSegments) (h : col < sh.prefixWidth k),
      sh.prefixWidth (findSegAux sh col k hk h).val ≤ col ∧
        col < sh.prefixWidth ((findSegAux sh col k hk h).val + 1)
  | 0, _, h => by simp at h
  | k + 1, hk, h => by
    unfold findSegAux
    split_ifs with hlt
    · exact findSegAux_spec sh col k (Nat.le_of_succ_le hk) hlt
    · exact ⟨Nat.le_of_not_lt hlt, h⟩

/-- The unique segment containing 0-indexed column `col < sh.width`. -/
def colSegment (sh : GDShape) (col : ℕ) (hcol : col < sh.width) : Fin sh.numSegments :=
  findSegAux sh col sh.numSegments le_rfl (by simpa [prefixWidth_numSegments] using hcol)

theorem prefixWidth_colSegment_le (sh : GDShape) (col : ℕ) (hcol : col < sh.width) :
    sh.prefixWidth (sh.colSegment col hcol).val ≤ col :=
  (findSegAux_spec sh col sh.numSegments le_rfl _).1

theorem lt_prefixWidth_colSegment_succ (sh : GDShape) (col : ℕ) (hcol : col < sh.width) :
    col < sh.prefixWidth ((sh.colSegment col hcol).val + 1) :=
  (findSegAux_spec sh col sh.numSegments le_rfl _).2

theorem colSegment_unique (sh : GDShape) {col : ℕ} (hcol : col < sh.width)
    {i : Fin sh.numSegments} (hlo : sh.prefixWidth i.val ≤ col)
    (hhi : col < sh.prefixWidth (i.val + 1)) : sh.colSegment col hcol = i := by
  have hlo' := sh.prefixWidth_colSegment_le col hcol
  have hhi' := sh.lt_prefixWidth_colSegment_succ col hcol
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hmono : sh.prefixWidth ((sh.colSegment col hcol).val + 1) ≤ sh.prefixWidth i.val :=
      sh.prefixWidth_mono hlt
    omega
  · have hmono : sh.prefixWidth (i.val + 1) ≤ sh.prefixWidth (sh.colSegment col hcol).val :=
      sh.prefixWidth_mono hgt
    omega

/-- The 0-indexed character offset within segment `sh.colSegment col hcol`. -/
def colOffset (sh : GDShape) (col : ℕ) (hcol : col < sh.width) :
    Fin (sh.seg (sh.colSegment col hcol)).width :=
  ⟨col - sh.prefixWidth (sh.colSegment col hcol).val, by
    have hlo := sh.prefixWidth_colSegment_le col hcol
    have hhi := sh.lt_prefixWidth_colSegment_succ col hcol
    rw [sh.prefixWidth_succ] at hhi
    omega⟩

theorem colSegment_prefixWidth_add (sh : GDShape) (i : Fin sh.numSegments)
    (off : Fin (sh.seg i).width) (hcol : sh.prefixWidth i.val + off.val < sh.width) :
    sh.colSegment (sh.prefixWidth i.val + off.val) hcol = i := by
  apply sh.colSegment_unique hcol (Nat.le_add_right _ _)
  rw [sh.prefixWidth_succ]
  exact Nat.add_lt_add_left off.isLt _

end GDShape

/-- A single segment `T[i]` of a generalised degenerate string over alphabet `α`: a non-empty
indexed family of strings of common positive length `width`. -/
@[ext]
structure GDSegment (α : Type u) where
  /-- Common length `k_i` of every string in the segment. -/
  width : ℕ
  /-- Number of strings `|T[i]|` in the segment. -/
  card : ℕ
  /-- Positive string length (`k_i > 0`). -/
  width_pos : 0 < width
  /-- Positive segment cardinality (`|T[i]| > 0`). -/
  card_pos : 0 < card
  /-- Indexed strings `T[i][s][c]`. -/
  strings : Fin card → Fin width → α

/-- Shape of a single segment. -/
@[expose] def GDSegment.shape {α : Type u} (seg : GDSegment α) : GDSegmentShape :=
  ⟨seg.width, seg.card, seg.width_pos, seg.card_pos⟩

/-- A generalised degenerate (GD) string `T[0..n-1]` over alphabet `α` (Section 2.1). -/
@[ext]
structure GDString (α : Type u) where
  /-- Number of segments `n`. -/
  numSegments : ℕ
  /-- Sequence of segments `T[i]`. -/
  segments : Fin numSegments → GDSegment α

/-- Character assignment populating a fixed `GDShape` over alphabet `α`. -/
abbrev GDInstance (sh : GDShape) (α : Type u) : Type u :=
  ∀ i : Fin sh.numSegments, Fin (sh.seg i).card → Fin (sh.seg i).width → α

namespace GDString

variable {α : Type u}

/-- Structural shape of a GD string `T`. -/
@[expose] def shape (T : GDString α) : GDShape where
  numSegments := T.numSegments
  seg i := (T.segments i).shape

@[simp]
theorem shape_numSegments (T : GDString α) : T.shape.numSegments = T.numSegments := rfl

@[simp]
theorem shape_seg_width (T : GDString α) (i : Fin T.numSegments) :
    (T.shape.seg i).width = (T.segments i).width := rfl

@[simp]
theorem shape_seg_card (T : GDString α) (i : Fin T.numSegments) :
    (T.shape.seg i).card = (T.segments i).card := rfl

/-- Construct a `GDString α` from a fixed structural shape `sh` and character assignment `inst`. -/
@[expose] def ofInstance (sh : GDShape) (inst : GDInstance sh α) : GDString α where
  numSegments := sh.numSegments
  segments i :=
    { width := (sh.seg i).width
      card := (sh.seg i).card
      width_pos := (sh.seg i).width_pos
      card_pos := (sh.seg i).card_pos
      strings := inst i }

@[simp]
theorem shape_ofInstance (sh : GDShape) (inst : GDInstance sh α) :
    (ofInstance sh inst).shape = sh := by
  ext <;> rfl

theorem ofInstance_segments_strings (sh : GDShape) (inst : GDInstance sh α)
    (i : Fin sh.numSegments) (s : Fin (sh.seg i).card) (c : Fin (sh.seg i).width) :
    ((ofInstance sh inst).segments i).strings s c = inst i s c := rfl

/-- Extract the character assignment of a `GDString` on its own shape. -/
@[expose] def toInstance (T : GDString α) : GDInstance T.shape α :=
  fun i => (T.segments i).strings

@[simp]
theorem ofInstance_toInstance (T : GDString α) :
    ofInstance T.shape T.toInstance = T := by
  cases T
  rfl

/-- Total width `W = ∑ i, k_i` of a GD string. -/
@[expose] def width (T : GDString α) : ℕ := T.shape.width

/-- Total size `N = ∑ i, |T[i]| * k_i` of a GD string. -/
@[expose] def size (T : GDString α) : ℕ := T.shape.size

/-- Cumulative width `∑_{i < r} k_i` of the first `r` segments of `T`. -/
@[expose] def prefixWidth (T : GDString α) (r : ℕ) : ℕ := T.shape.prefixWidth r

@[simp]
theorem prefixWidth_zero (T : GDString α) : T.prefixWidth 0 = 0 :=
  T.shape.prefixWidth_zero

@[simp]
theorem prefixWidth_numSegments (T : GDString α) : T.prefixWidth T.numSegments = T.width :=
  T.shape.prefixWidth_numSegments

theorem prefixWidth_succ (T : GDString α) (i : Fin T.numSegments) :
    T.prefixWidth (i.val + 1) = T.prefixWidth i.val + (T.segments i).width :=
  T.shape.prefixWidth_succ i

theorem prefixWidth_mono (T : GDString α) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    T.prefixWidth r₁ ≤ T.prefixWidth r₂ :=
  T.shape.prefixWidth_mono h

theorem prefixWidth_le_width (T : GDString α) (r : ℕ) : T.prefixWidth r ≤ T.width :=
  T.shape.prefixWidth_le_width r

theorem prefixWidth_ofInstance (sh : GDShape) (inst : GDInstance sh α) (r : ℕ) :
    (ofInstance sh inst).prefixWidth r = sh.prefixWidth r := by
  rw [prefixWidth, shape_ofInstance]

/-- A selection of one string from each segment of `T`. -/
abbrev Choice (T : GDString α) : Type :=
  ∀ i : Fin T.numSegments, Fin (T.segments i).card

/-- Canonical choice picking index `0` in every segment (guaranteed valid by `card_pos`). -/
def defaultChoice (T : GDString α) : T.Choice :=
  fun i => ⟨0, (T.segments i).card_pos⟩

/-- Character at 0-indexed column `col < T.width` under segment selection `choice`. -/
def charAt (T : GDString α) (choice : T.Choice) (col : ℕ) (hcol : col < T.width) : α :=
  let i := T.shape.colSegment col hcol
  let off := T.shape.colOffset col hcol
  (T.segments i).strings (choice i) off

private theorem charAt_eq_of_seg (T : GDString α) (choice : T.Choice) (col : ℕ)
    (hcol : col < T.width) (i : Fin T.numSegments) (hseg : T.shape.colSegment col hcol = i)
    (off : Fin (T.segments i).width)
    (hoff : off.val = col - T.prefixWidth i.val) :
    T.charAt choice col hcol = (T.segments i).strings (choice i) off := by
  unfold charAt
  have hcol' : ∀ (j : Fin T.numSegments) (hj : T.shape.colSegment col hcol = j)
      (off' : Fin (T.segments j).width),
      off'.val = col - T.prefixWidth j.val →
      (T.segments (T.shape.colSegment col hcol)).strings
        (choice (T.shape.colSegment col hcol)) (T.shape.colOffset col hcol) =
        (T.segments j).strings (choice j) off' := by
    intro j hj off' hoff'
    subst hj
    congr 1
    ext
    exact hoff'.symm
  exact hcol' i hseg off hoff

theorem charAt_prefixWidth_add (T : GDString α) (choice : T.Choice) (i : Fin T.numSegments)
    (off : Fin (T.segments i).width) (hcol : T.prefixWidth i.val + off.val < T.width) :
    T.charAt choice (T.prefixWidth i.val + off.val) hcol = (T.segments i).strings (choice i) off :=
  T.charAt_eq_of_seg choice (T.prefixWidth i.val + off.val) hcol i
    (T.shape.colSegment_prefixWidth_add i off hcol) off (by omega)

theorem charAt_congr (T : GDString α) {choice₁ choice₂ : T.Choice} {col : ℕ}
    (hcol : col < T.width) (h : choice₁ (T.shape.colSegment col hcol) =
      choice₂ (T.shape.colSegment col hcol)) :
    T.charAt choice₁ col hcol = T.charAt choice₂ col hcol := by
  simp only [charAt, h]

/-- Realized string `S_0 S_1 ... S_{n-1}` corresponding to a choice of one string per segment. -/
def realize (T : GDString α) (choice : T.Choice) : List α :=
  List.ofFn fun col : Fin T.width => T.charAt choice col.val col.isLt

/-- The language of `T` (Section 2.1): the set of concatenations `S_0 S_1 ... S_{n-1}` with
`S_i ∈ T[i]`. -/
def language (T : GDString α) : Set (List α) :=
  Set.range T.realize

@[simp]
theorem length_realize (T : GDString α) (choice : T.Choice) :
    (T.realize choice).length = T.width := by
  simp [realize]

theorem realize_getElem (T : GDString α) (choice : T.Choice) (col : ℕ)
    (hcol : col < (T.realize choice).length) :
    (T.realize choice)[col] = T.charAt choice col (by simpa using hcol) := by
  simp [realize]

/-- Explicit concatenation of the chosen segment strings `S_0 ++ S_1 ++ ... ++ S_{n-1}`. -/
def concatRealize (T : GDString α) (choice : T.Choice) : List α :=
  (List.ofFn fun i : Fin T.numSegments => List.ofFn ((T.segments i).strings (choice i))).flatten

private theorem length_concatRealize_take (T : GDString α) (choice : T.Choice) :
    ∀ (r : ℕ) (_hr : r ≤ T.numSegments),
      ((List.ofFn fun i : Fin T.numSegments =>
          List.ofFn ((T.segments i).strings (choice i))).take r).flatten.length =
        T.prefixWidth r
  | 0, _ => by simp [prefixWidth]
  | r + 1, hr => by
    have hr' : r < T.numSegments := hr
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hr']), Option.toList_some,
      List.flatten_append, List.length_append, List.flatten_singleton, List.getElem_ofFn,
      List.length_ofFn, length_concatRealize_take T choice r (Nat.le_of_succ_le hr)]
    exact (T.shape.prefixWidth_succ ⟨r, hr'⟩).symm

private theorem concatRealize_take_getElem (T : GDString α) (choice : T.Choice) :
    ∀ (r : ℕ) (hr : r ≤ T.numSegments) (col : ℕ) (hcol : col < T.prefixWidth r),
      (((List.ofFn fun i : Fin T.numSegments =>
          List.ofFn ((T.segments i).strings (choice i))).take r).flatten)[col]'(by
            rw [length_concatRealize_take T choice r hr]; exact hcol) =
        T.charAt choice col (lt_of_lt_of_le hcol (T.prefixWidth_le_width r))
  | 0, _, col, hcol => by simp at hcol
  | r + 1, hr, col, hcol => by
    have hr' : r < T.numSegments := hr
    have hlen := length_concatRealize_take T choice r (Nat.le_of_succ_le hr)
    have hsplit :
        ((List.ofFn fun i : Fin T.numSegments =>
            List.ofFn ((T.segments i).strings (choice i))).take (r + 1)).flatten =
          ((List.ofFn fun i : Fin T.numSegments =>
              List.ofFn ((T.segments i).strings (choice i))).take r).flatten ++
            List.ofFn ((T.segments ⟨r, hr'⟩).strings (choice ⟨r, hr'⟩)) := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hr']), Option.toList_some,
        List.flatten_append, List.flatten_singleton, List.getElem_ofFn]
    have hget : ∀ (L₁ L₂ : List α) (h : L₁ = L₂) (idx : ℕ) (h1 : idx < L₁.length),
        L₁[idx]'h1 = L₂[idx]'(h ▸ h1) := by
      rintro _ _ rfl _ _; rfl
    rw [hget _ _ hsplit col _]
    by_cases hlt : col < T.prefixWidth r
    · rw [List.getElem_append_left (by omega)]
      exact concatRealize_take_getElem T choice r (Nat.le_of_succ_le hr) col hlt
    · rw [List.getElem_append_right (by omega), List.getElem_ofFn]
      have hge : T.prefixWidth r ≤ col := Nat.le_of_not_lt hlt
      have hsucc : T.prefixWidth (r + 1) = T.prefixWidth r + (T.segments ⟨r, hr'⟩).width :=
        T.prefixWidth_succ ⟨r, hr'⟩
      have hoff : col - T.prefixWidth r < (T.segments ⟨r, hr'⟩).width := by omega
      have heq_col : T.prefixWidth r + (col - T.prefixWidth r) = col := Nat.add_sub_of_le hge
      have hsub : col - ((List.ofFn fun i : Fin T.numSegments =>
          List.ofFn ((T.segments i).strings (choice i))).take r).flatten.length =
            col - T.prefixWidth r := by rw [hlen]
      have hfin : (⟨col - ((List.ofFn fun i : Fin T.numSegments =>
          List.ofFn ((T.segments i).strings (choice i))).take r).flatten.length, by omega⟩ :
            Fin (T.segments ⟨r, hr'⟩).width) = ⟨col - T.prefixWidth r, hoff⟩ :=
        Fin.ext hsub
      rw [hfin]
      have hchar := T.charAt_prefixWidth_add choice ⟨r, hr'⟩ ⟨col - T.prefixWidth r, hoff⟩
        (by rw [heq_col]; exact lt_of_lt_of_le hcol (T.prefixWidth_le_width (r + 1)))
      have harg : ∀ (a b : ℕ) (ha : a < T.width) (hb : b < T.width),
          a = b → T.charAt choice a ha = T.charAt choice b hb := by
        rintro _ _ _ _ rfl; rfl
      exact hchar.symm.trans (harg _ _ _ _ heq_col)

/-- `realize` coincides with the concatenation `S_0 ++ S_1 ++ ... ++ S_{n-1}` of the chosen
segment strings. -/
theorem concatRealize_eq_realize (T : GDString α) (choice : T.Choice) :
    T.concatRealize choice = T.realize choice := by
  have htake : (List.ofFn fun i : Fin T.numSegments =>
      List.ofFn ((T.segments i).strings (choice i))).take T.numSegments =
      List.ofFn fun i : Fin T.numSegments =>
        List.ofFn ((T.segments i).strings (choice i)) := by
    rw [List.take_of_length_le (by simp)]
  have hlen : (T.concatRealize choice).length = T.width := by
    unfold concatRealize
    rw [← htake, length_concatRealize_take T choice T.numSegments le_rfl]
    exact T.prefixWidth_numSegments
  refine List.ext_getElem (by rw [hlen, length_realize]) fun col h1 h2 => ?_
  rw [realize_getElem]
  have hcol : col < T.prefixWidth T.numSegments := by
    rw [T.prefixWidth_numSegments]
    exact hlen ▸ h1
  have haux := concatRealize_take_getElem T choice T.numSegments le_rfl col hcol
  have hget : ∀ (L₁ L₂ : List α) (h : L₁ = L₂) (idx : ℕ) (ha : idx < L₁.length),
      L₁[idx]'ha = L₂[idx]'(h ▸ ha) := by
    rintro _ _ rfl _ _; rfl
  have hflat : T.concatRealize choice =
      ((List.ofFn fun i : Fin T.numSegments =>
        List.ofFn ((T.segments i).strings (choice i))).take T.numSegments).flatten := by
    unfold concatRealize
    rw [htake]
  rw [hget _ _ hflat col h1]
  exact haux

end GDString

/-! ### Problem 1: Pattern Matching in GD Strings -/

section Matching

variable {α : Type u}

/-- Pattern `P` has a match in `T` starting at 0-indexed column `c`. -/
@[expose] def HasMatchAt (T : GDString α) {m : ℕ} (P : Fin m → α) (c : ℕ) : Prop :=
  ∃ hcm : c + m ≤ T.width,
    ∃ choice : T.Choice, ∀ r : Fin m, T.charAt choice (c + r.val) (by omega) = P r

/-- Pattern `P` has a match within the prefix `T[0..prefSegs-1]` starting at 0-indexed column
`c`. -/
@[expose] def HasMatchAtInPrefix (T : GDString α) {m : ℕ} (P : Fin m → α) (prefSegs c : ℕ) : Prop :=
  ∃ hcm : c + m ≤ T.prefixWidth prefSegs,
    ∃ choice : T.Choice,
      ∀ r : Fin m,
        T.charAt choice (c + r.val)
          (lt_of_lt_of_le (by omega) (T.prefixWidth_le_width prefSegs)) = P r

/-- Pattern `P` has an occurrence inside `T` (Problem 1). -/
@[expose] def HasMatch (T : GDString α) {m : ℕ} (P : Fin m → α) : Prop :=
  ∃ c : ℕ, HasMatchAt T P c

/-- Case (i) of Section 2.1: `P` occurs as a substring of some single string `S ∈ T[i]`. -/
@[expose] def HasInSegmentMatch (T : GDString α) {m : ℕ} (P : Fin m → α) : Prop :=
  ∃ (i : Fin T.numSegments) (s : Fin (T.segments i).card) (a : ℕ)
    (ha : a + m ≤ (T.segments i).width),
    ∀ r : Fin m, (T.segments i).strings s ⟨a + r.val, by omega⟩ = P r

/-- Case (ii) of Section 2.1: `P` spans across at least two segments `T[i], ..., T[j]` (`i < j`),
starting at offset `a < k_i` in `T[i]` and ending at prefix length `0 < b ≤ k_j` in `T[j]`. -/
@[expose] def HasCrossSegmentMatch (T : GDString α) {m : ℕ} (P : Fin m → α) : Prop :=
  ∃ (i j : Fin T.numSegments) (_hij : i.val < j.val) (a b : ℕ),
    a < (T.segments i).width ∧ 0 < b ∧ b ≤ (T.segments j).width ∧
      T.prefixWidth j.val + b = T.prefixWidth i.val + a + m ∧
      HasMatchAt T P (T.prefixWidth i.val + a)

/-- `HasMatchAtInPrefix` at `prefSegs = T.numSegments` coincides with `HasMatchAt`. -/
theorem hasMatchAtInPrefix_numSegments_iff (T : GDString α) {m : ℕ} (P : Fin m → α) (c : ℕ) :
    HasMatchAtInPrefix T P T.numSegments c ↔ HasMatchAt T P c := by
  simp only [HasMatchAtInPrefix, HasMatchAt, GDString.prefixWidth_numSegments]

/-- `HasMatch` is equivalent to `List.ofFn P` occurring as a contiguous substring (`<:+:`) of some
string in `T.language`. -/
theorem hasMatch_iff_exists_language_infix (T : GDString α) {m : ℕ} (P : Fin m → α) :
    HasMatch T P ↔ ∃ w ∈ T.language, List.ofFn P <:+: w := by
  constructor
  · rintro ⟨c, hcm, choice, hmatch⟩
    refine ⟨T.realize choice, ⟨choice, rfl⟩, ?_⟩
    refine ⟨(T.realize choice).take c, (T.realize choice).drop (c + m), ?_⟩
    have hlen : (T.realize choice).length = T.width := T.length_realize choice
    have hmid : ((T.realize choice).drop c).take m = List.ofFn P := by
      refine List.ext_getElem (by simp; omega) fun r h1 h2 => ?_
      rw [List.getElem_take, List.getElem_drop, T.realize_getElem, List.getElem_ofFn]
      exact hmatch ⟨r, by simpa using h2⟩
    have hsplit : (T.realize choice).drop c =
        ((T.realize choice).drop c).take m ++ ((T.realize choice).drop c).drop m :=
      (List.take_append_drop m _).symm
    rw [List.drop_drop] at hsplit
    rw [← hmid, List.append_assoc, ← hsplit, List.take_append_drop]
  · rintro ⟨w, ⟨choice, rfl⟩, ⟨l₁, l₂, hlw⟩⟩
    have hlen : (T.realize choice).length = T.width := T.length_realize choice
    have hcm : l₁.length + m ≤ T.width := by
      have := congrArg List.length hlw
      simp only [List.length_append, List.length_ofFn, hlen] at this
      omega
    refine ⟨l₁.length, hcm, choice, fun r => ?_⟩
    have hget := congrArg (fun L : List α => L[l₁.length + r.val]?) hlw
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [r.isLt]),
      List.getElem?_eq_getElem (by simp [r.isLt]), List.getElem_ofFn,
      List.getElem?_eq_getElem (by rw [hlen]; omega), T.realize_getElem] at hget
    exact Option.some.inj hget.symm

/-- For every non-empty pattern `P` (`0 < m`), `HasMatch T P` holds if and only if either
Case (i) (`HasInSegmentMatch`) or Case (ii) (`HasCrossSegmentMatch`) of Section 2.1 holds. -/
theorem hasMatch_iff_inSegment_or_crossSegment (T : GDString α) {m : ℕ} (hm : 0 < m)
    (P : Fin m → α) :
    HasMatch T P ↔ HasInSegmentMatch T P ∨ HasCrossSegmentMatch T P := by
  constructor
  · rintro ⟨c, hcm, choice, hmatch⟩
    have hc : c < T.width := by omega
    have hend : c + m - 1 < T.width := by omega
    set i := T.shape.colSegment c hc
    set j := T.shape.colSegment (c + m - 1) hend
    have hi_lo : T.prefixWidth i.val ≤ c := T.shape.prefixWidth_colSegment_le c hc
    have hi_hi : c < T.prefixWidth (i.val + 1) := T.shape.lt_prefixWidth_colSegment_succ c hc
    have hj_lo : T.prefixWidth j.val ≤ c + m - 1 :=
      T.shape.prefixWidth_colSegment_le (c + m - 1) hend
    have hj_hi : c + m - 1 < T.prefixWidth (j.val + 1) :=
      T.shape.lt_prefixWidth_colSegment_succ (c + m - 1) hend
    have hij_le : i.val ≤ j.val := by
      by_contra hlt
      have hgt : j.val + 1 ≤ i.val := by omega
      have := T.shape.prefixWidth_mono hgt
      change T.prefixWidth (j.val + 1) ≤ T.prefixWidth i.val at this
      omega
    rcases eq_or_lt_of_le hij_le with heq | hlt
    · left
      have hji : j = i := Fin.ext heq.symm
      rw [hji] at hj_hi
      have hsucc := T.shape.prefixWidth_succ i
      change T.prefixWidth (i.val + 1) = T.prefixWidth i.val + (T.segments i).width at hsucc
      refine ⟨i, choice i, c - T.prefixWidth i.val, by omega, fun r => ?_⟩
      have hcol : T.prefixWidth i.val + (c - T.prefixWidth i.val + r.val) = c + r.val := by omega
      have hchar := T.charAt_prefixWidth_add choice i ⟨c - T.prefixWidth i.val + r.val, by omega⟩
        (by rw [hcol]; omega)
      rw [← hchar]
      convert hmatch r using 2
    · right
      have hsucc_i := T.shape.prefixWidth_succ i
      have hsucc_j := T.shape.prefixWidth_succ j
      change T.prefixWidth (i.val + 1) = T.prefixWidth i.val + (T.segments i).width at hsucc_i
      change T.prefixWidth (j.val + 1) = T.prefixWidth j.val + (T.segments j).width at hsucc_j
      refine ⟨i, j, hlt, c - T.prefixWidth i.val, c + m - T.prefixWidth j.val,
        by omega, by omega, by omega, by omega, ?_⟩
      have hceq : T.prefixWidth i.val + (c - T.prefixWidth i.val) = c := Nat.add_sub_of_le hi_lo
      rw [hceq]
      exact ⟨hcm, choice, hmatch⟩
  · rintro (⟨i, s, a, ha, hmatch⟩ | ⟨i, j, _hij, a, b, _ha, _hb0, _hb, _heq, hmatch⟩)
    · have hsucc : T.prefixWidth (i.val + 1) = T.prefixWidth i.val + (T.segments i).width :=
        T.shape.prefixWidth_succ i
      have hle : T.prefixWidth (i.val + 1) ≤ T.width := T.shape.prefixWidth_le_width (i.val + 1)
      refine ⟨T.prefixWidth i.val + a, by omega, ?_⟩
      classical
      let choice : T.Choice := fun t => if ht : t = i then ht ▸ s else T.defaultChoice t
      refine ⟨choice, fun r => ?_⟩
      have hcol_eq : T.prefixWidth i.val + a + r.val = T.prefixWidth i.val + (a + r.val) := by
        omega
      have hchar := T.charAt_prefixWidth_add choice i ⟨a + r.val, by omega⟩ (by omega)
      have hci : choice i = s := by simp [choice]
      rw [hci] at hchar
      have harg : ∀ (x y : ℕ) (hx : x < T.width) (hy : y < T.width),
          x = y → T.charAt choice x hx = T.charAt choice y hy := by
        rintro _ _ _ _ rfl; rfl
      exact (harg _ _ _ _ hcol_eq).trans (hchar.trans (hmatch r))
    · exact ⟨T.prefixWidth i.val + a, hmatch⟩

/-- Prefix `P[0..len-1]` matches a suffix of the prefix GD string `T[0..prefSegs-1]`. -/
@[expose] def SuffixMatch (T : GDString α) {m : ℕ} (P : Fin m → α) (prefSegs len : ℕ) : Prop :=
  ∃ hlen : len ≤ T.prefixWidth prefSegs,
    ∃ hlm : len ≤ m,
      ∃ choice : T.Choice,
        ∀ r : Fin len,
          T.charAt choice (T.prefixWidth prefSegs - len + r.val)
            (lt_of_lt_of_le (by omega) (T.prefixWidth_le_width prefSegs)) =
            P ⟨r.val, by omega⟩

theorem suffixMatch_zero (T : GDString α) {m : ℕ} (P : Fin m → α) (prefSegs : ℕ) :
    SuffixMatch T P prefSegs 0 :=
  ⟨Nat.zero_le _, Nat.zero_le _, T.defaultChoice, fun r => Fin.elim0 r⟩

theorem suffixMatch_prefix_zero_iff (T : GDString α) {m : ℕ} (P : Fin m → α) (len : ℕ) :
    SuffixMatch T P 0 len ↔ len = 0 := by
  constructor
  · rintro ⟨hle, _, _⟩
    simp only [GDString.prefixWidth, GDShape.prefixWidth_zero] at hle
    omega
  · rintro rfl
    exact suffixMatch_zero T P 0

end Matching

/-! ### Oracle Functions and Subroutine 1 -/

section ThreadDynamics

variable {α : Type u}

/-- Outer Grover oracle `f₁(h)` (Section 3 & Section 5): `P` has a match in `T` starting at some
0-indexed column `h + r * m`. -/
@[expose] def f1Oracle (T : GDString α) {m : ℕ} (P : Fin m → α) (h : Fin m) : Prop :=
  ∃ r : ℕ, HasMatchAt T P (h.val + r * m)

/-- Boolean extension predicate `ext(j, i, k_i)`: true iff `j + k_i ≤ m` and `P[j..j+k_i-1]` equals
some string in `T[i]`. -/
@[expose] def extPred [DecidableEq α] (T : GDString α) {m : ℕ} (P : Fin m → α)
    (i : Fin T.numSegments) (j : ℕ) : Bool :=
  if hj : j + (T.segments i).width ≤ m then
    decide (∃ s : Fin (T.segments i).card,
      ∀ c : Fin (T.segments i).width,
        (T.segments i).strings s c = P ⟨j + c.val, by omega⟩)
  else
    false

/-- Boolean suffix-match predicate `sm(j, i, k_i)`: true iff `j ≤ m`, `m - j ≤ k_i`, and the
suffix `P[j..m-1]` is a prefix of some string in `T[i]`. -/
@[expose] def smPred [DecidableEq α] (T : GDString α) {m : ℕ} (P : Fin m → α)
    (i : Fin T.numSegments) (j : ℕ) : Bool :=
  if hj : j ≤ m ∧ m - j ≤ (T.segments i).width then
    decide (∃ s : Fin (T.segments i).card,
      ∀ c : Fin (m - j),
        (T.segments i).strings s ⟨c.val, by omega⟩ = P ⟨j + c.val, by omega⟩)
  else
    false

/-- Boolean prefix-match predicate `pm(j', i, k_i)`: true iff `j' ≤ m`, `j' ≤ k_i`, and the prefix
`P[0..j'-1]` is a suffix of some string in `T[i]`. -/
@[expose] def pmPred [DecidableEq α] (T : GDString α) {m : ℕ} (P : Fin m → α)
    (i : Fin T.numSegments) (j' : ℕ) : Bool :=
  if hj : j' ≤ m ∧ j' ≤ (T.segments i).width then
    decide (∃ s : Fin (T.segments i).card,
      ∀ c : Fin j',
        (T.segments i).strings s ⟨(T.segments i).width - j' + c.val, by omega⟩ =
          P ⟨c.val, by omega⟩)
  else
    false

theorem extPred_eq_true [DecidableEq α] (T : GDString α) {m : ℕ} (P : Fin m → α)
    (i : Fin T.numSegments) (j : ℕ) :
    extPred T P i j = true ↔
      ∃ (hj : j + (T.segments i).width ≤ m) (s : Fin (T.segments i).card),
        ∀ c : Fin (T.segments i).width,
          (T.segments i).strings s c = P ⟨j + c.val, by omega⟩ := by
  unfold extPred
  split_ifs with hj
  · simp [hj]
  · simp only [false_iff]
    rintro ⟨h, _⟩
    exact hj h

theorem smPred_eq_true [DecidableEq α] (T : GDString α) {m : ℕ} (P : Fin m → α)
    (i : Fin T.numSegments) (j : ℕ) :
    smPred T P i j = true ↔
      ∃ (hj : j ≤ m ∧ m - j ≤ (T.segments i).width) (s : Fin (T.segments i).card),
        ∀ c : Fin (m - j),
          (T.segments i).strings s ⟨c.val, by omega⟩ = P ⟨j + c.val, by omega⟩ := by
  unfold smPred
  split_ifs with hj
  · simp [hj]
  · simp only [false_iff]
    rintro ⟨h, _⟩
    exact hj h

theorem pmPred_eq_true [DecidableEq α] (T : GDString α) {m : ℕ} (P : Fin m → α)
    (i : Fin T.numSegments) (j' : ℕ) :
    pmPred T P i j' = true ↔
      ∃ (hj : j' ≤ m ∧ j' ≤ (T.segments i).width) (s : Fin (T.segments i).card),
        ∀ c : Fin j',
          (T.segments i).strings s ⟨(T.segments i).width - j' + c.val, by omega⟩ =
            P ⟨c.val, by omega⟩ := by
  unfold pmPred
  split_ifs with hj
  · simp [hj]
  · simp only [false_iff]
    rintro ⟨h, _⟩
    exact hj h

/-- State of one pattern-matching thread `(pref, active, matched)` between iterations. -/
@[ext]
structure ThreadState where
  /-- Length `j ∈ [0, m)` of the currently tracked prefix `P[0..j-1]`. -/
  pref : ℕ
  /-- `active = true` iff `P[0..pref-1]` matches a suffix of the processed prefix of `T`. -/
  active : Bool
  /-- `matched = true` iff this thread has detected a full match of `P`. -/
  matched : Bool

instance instDecidableEqThreadState : DecidableEq ThreadState :=
  fun a b =>
    decidable_of_iff (a.pref = b.pref ∧ a.active = b.active ∧ a.matched = b.matched)
      ⟨fun ⟨h1, h2, h3⟩ => ThreadState.ext h1 h2 h3,
       fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩

/-- Initial state of thread `h : Fin m` before iteration `0`: `pref = (m - h) % m`, `active = true`
iff `h = 0` (the empty prefix matches the empty suffix), and `matched = false`. -/
@[expose] def initThreadState {m : ℕ} (h : Fin m) : ThreadState where
  pref := (m - h.val) % m
  active := decide (h.val = 0)
  matched := false

theorem initThreadState_pref {m : ℕ} (h : Fin m) :
    (initThreadState h).pref = (m - h.val) % m := rfl

theorem initThreadState_active {m : ℕ} (h : Fin m) :
    (initThreadState h).active = decide (h.val = 0) := rfl

theorem initThreadState_matched {m : ℕ} (h : Fin m) :
    (initThreadState h).matched = false := rfl

/-- Single-segment update step (Subroutine 1 `\label{algo:variable-updates}` unified with
Section 6 `\label{sec:dropping-assumptions}`): when `pref + k_i < m` it extends the active prefix
via `extPred`, and when `pref + k_i ≥ m` it checks completion via `smPred` and starts a new prefix
via `pmPred` with updated `pref' = (pref + k_i) % m`. -/
@[expose] def threadStep [DecidableEq α] (T : GDString α) {m : ℕ} (P : Fin m → α)
    (i : Fin T.numSegments) (st : ThreadState) : ThreadState :=
  let ki := (T.segments i).width
  if st.pref + ki < m then
    { pref := st.pref + ki
      active := st.active && extPred T P i st.pref
      matched := st.matched }
  else
    { pref := (st.pref + ki) % m
      active := pmPred T P i ((st.pref + ki) % m)
      matched := st.matched || (smPred T P i st.pref && st.active) }

theorem threadStep_of_lt [DecidableEq α] (T : GDString α) {m : ℕ} (P : Fin m → α)
    (i : Fin T.numSegments) (st : ThreadState) (hlt : st.pref + (T.segments i).width < m) :
    threadStep T P i st =
      { pref := st.pref + (T.segments i).width
        active := st.active && extPred T P i st.pref
        matched := st.matched } := by
  simp [threadStep, hlt]

theorem threadStep_of_ge [DecidableEq α] (T : GDString α) {m : ℕ} (P : Fin m → α)
    (i : Fin T.numSegments) (st : ThreadState) (hge : m ≤ st.pref + (T.segments i).width) :
    threadStep T P i st =
      { pref := (st.pref + (T.segments i).width) % m
        active := pmPred T P i ((st.pref + (T.segments i).width) % m)
        matched := st.matched || (smPred T P i st.pref && st.active) } := by
  have hnot : ¬ st.pref + (T.segments i).width < m := Nat.not_lt.mpr hge
  simp [threadStep, hnot]

/-- State of thread `h` after processing the first `r` segments `T[0..r-1]`. -/
@[expose] def runThreadsPrefix [DecidableEq α] (T : GDString α) {m : ℕ} (P : Fin m → α)
    (h : Fin m) : ℕ → ThreadState
  | 0 => initThreadState h
  | r + 1 =>
    if hr : r < T.numSegments then
      threadStep T P ⟨r, hr⟩ (runThreadsPrefix T P h r)
    else
      runThreadsPrefix T P h r

/-- Final state of thread `h` after scanning all `n` segments of `T`. -/
@[expose] def runThreads [DecidableEq α] (T : GDString α) {m : ℕ} (P : Fin m → α)
    (h : Fin m) : ThreadState :=
  runThreadsPrefix T P h T.numSegments

theorem runThreads_eq_prefix [DecidableEq α] (T : GDString α) {m : ℕ} (P : Fin m → α)
    (h : Fin m) : runThreads T P h = runThreadsPrefix T P h T.numSegments := rfl

@[simp]
theorem runThreadsPrefix_zero [DecidableEq α] (T : GDString α) {m : ℕ} (P : Fin m → α)
    (h : Fin m) : runThreadsPrefix T P h 0 = initThreadState h := rfl

theorem runThreadsPrefix_succ [DecidableEq α] (T : GDString α) {m : ℕ} (P : Fin m → α)
    (h : Fin m) {r : ℕ} (hr : r < T.numSegments) :
    runThreadsPrefix T P h (r + 1) = threadStep T P ⟨r, hr⟩ (runThreadsPrefix T P h r) := by
  simp [runThreadsPrefix, hr]

end ThreadDynamics

end Papers.arxiv_2603_16297
