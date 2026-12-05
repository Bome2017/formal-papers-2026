module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estéban Gabory, "Algorithms and Indexing
   Lower Bounds for Variable String Matching", arXiv:2607.08566,
   https://arxiv.org/abs/2607.08566. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2607_08566.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four-Letter ED-Indexing Reduction from Orthogonal Vectors (`Theorem 7`)

Formalization of Theorem 7 (`main.tex:330-332`, recalling [Gibney2020]) of Estéban Gabory,
*Algorithms and Indexing Lower Bounds for Variable String Matching* (`arXiv:2607.08566`), under
standard Lean axioms.

Given an Orthogonal Vectors instance `(X, Y)` of vectors in `{0, 1}^d`, we construct an
elastic-degenerate text `ovToEDText d X Y.length` over the 4-letter alphabet `FourAlpha`
(`{0, 1, #, $}`) and a single solid query pattern `ovToEDPattern d X.length Y` such that:

* `ovToEDText d X Y.length` occurs `ovToEDPattern d X.length Y` iff `(X, Y) ∈ OV` (when every
  vector in `X` has length at most `d`, in particular for `d = OV.dim (X, Y)`).
* `Fintype.card FourAlpha = 4`.
* Length `|T| = O(d (|X| + |Y|))`, pattern length `|P| = O(d |X| |Y|)`, and size
  `‖T‖ = O(d (|X|^2 + |X| |Y| + |Y|))` in general, tightening to `‖T‖ = O(d (|X|^2 + |Y|))`
  whenever `|Y| ≤ |X|` (in particular on balanced instances `|X| = |Y| = n` as in `main.tex:314`).

## Main definitions

* `FourAlpha`: the four-letter alphabet `{0, 1, #, $}`.
* `ovToEDText`: the 4-letter ED text `T` built from `X`, `d`, and `|Y|`.
* `ovToEDPattern`: the single solid query pattern `P` built from `Y`, `d`, and `|X|`.

## Main results

* `card_fourAlpha`: `Fintype.card FourAlpha = 4`.
* `ovToED_occurs_iff`: exact equivalence
  `(ovToEDText d X Y.length).Occurs (ovToEDPattern d X.length Y) ↔ (X, Y) ∈ OV`.
* `ovToEDText_length_le`, `ovToEDPattern_length_le`, `ovToEDText_size_le`,
  `ovToEDText_size_le_of_le`: length, pattern-length, and size bounds (`main.tex:330-332`).
* `theorem_ov_to_ed_reduction`: bundled Theorem 7 (`main.tex:330-332`).
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.Complexity

/-- The four-letter alphabet `{0, 1, #, $}` used in Theorem 7 (`main.tex:330-332`). -/
inductive FourAlpha : Type
  /-- Bit `0`. -/
  | zero
  /-- Bit `1`. -/
  | one
  /-- Vector delimiter `#`. -/
  | hash
  /-- Padding / wildcard separator `$`. -/
  | dollar
  deriving DecidableEq, Repr

instance : Fintype FourAlpha where
  elems := {.zero, .one, .hash, .dollar}
  complete x := by cases x <;> simp

/-- The alphabet `FourAlpha` has exact cardinality `4`. -/
theorem card_fourAlpha : Fintype.card FourAlpha = 4 := by decide

section Construction

/-- Block of `d + 2` dollar symbols `$^{d+2}`. -/
def dollarBlock (d : ℕ) : List FourAlpha :=
  List.replicate (d + 2) .dollar

/-- Encoding of a query vector `b ∈ {0, 1}^d` as `# b_0 ⋯ b_{d-1} #` of length `d + 2`. -/
def encPatVec (d : ℕ) (b : List Bool) : List FourAlpha :=
  .hash :: ((List.range d).map (fun j ↦ if b.getD j false then .one else .zero) ++ [.hash])

lemma encPatVec_length (d : ℕ) (b : List Bool) : (encPatVec d b).length = d + 2 := by
  simp [encPatVec]

/-- Single-symbol ED segment from a nonempty finite set of letters. -/
private def charSeg (cs : Finset FourAlpha) (hne : cs.Nonempty) : EDSegment FourAlpha :=
  ⟨cs.image (fun c ↦ [c]), hne.image _⟩

private lemma mem_charSeg_iff {cs : Finset FourAlpha} {hne : cs.Nonempty} {s : List FourAlpha} :
    s ∈ (charSeg cs hne).strings ↔ ∃ c ∈ cs, s = [c] := by
  simp [charSeg, eq_comm]

private lemma charSeg_size {cs : Finset FourAlpha} {hne : cs.Nonempty} :
    (charSeg cs hne).size = cs.card := by
  rw [EDSegment.size_eq_sum]
  unfold charSeg
  rw [Finset.sum_image (by intro a _ b _ h; simpa using h)]
  simp

/-- ED segments for one text vector `a ∈ {0, 1}^d`: `{#, $}` followed by `d` coordinate segments
(`{0, $}` if `a[j] = 1`, `{0, 1, $}` if `a[j] = 0`) followed by `{#, $}`. -/
def vecEDSegments (d : ℕ) (a : List Bool) : List (EDSegment FourAlpha) :=
  charSeg {.hash, .dollar} (by simp) ::
    ((List.range d).map (fun j ↦
      if a.getD j false then charSeg {.zero, .dollar} (by simp)
      else charSeg {.zero, .one, .dollar} (by simp)) ++
    [charSeg {.hash, .dollar} (by simp)])

/-- Universal vector gadget `U`: `{#}` followed by `d` copies of `{0, 1}` followed by `{#}`. -/
def univEDSegments (d : ℕ) : List (EDSegment FourAlpha) :=
  charSeg {.hash} (by simp) ::
    (List.replicate d (charSeg {.zero, .one} (by simp)) ++ [charSeg {.hash} (by simp)])

private lemma vecEDSegments_length (d : ℕ) (a : List Bool) :
    (vecEDSegments d a).length = d + 2 := by simp [vecEDSegments]

private lemma univEDSegments_length (d : ℕ) :
    (univEDSegments d).length = d + 2 := by simp [univEDSegments]

private lemma encPatVec_getElem_zero (d : ℕ) (b : List Bool) :
    (encPatVec d b)[0]'(by rw [encPatVec_length]; omega) = .hash := rfl

private lemma encPatVec_getElem_mid (d : ℕ) (b : List Bool) {j : ℕ} (hj : j < d) :
    (encPatVec d b)[j + 1]'(by rw [encPatVec_length]; omega) =
      if b.getD j false then .one else .zero := by
  unfold encPatVec; rw [List.getElem_cons_succ, List.getElem_append_left (by simp [hj])]; simp

private lemma encPatVec_getElem_last (d : ℕ) (b : List Bool) :
    (encPatVec d b)[d + 1]'(by rw [encPatVec_length]; omega) = .hash := by
  unfold encPatVec; rw [List.getElem_cons_succ, List.getElem_append_right (by simp)]; simp

private lemma vecEDSegments_getElem_zero (d : ℕ) (a : List Bool) :
    (vecEDSegments d a)[0]'(by rw [vecEDSegments_length]; omega) =
      charSeg {.hash, .dollar} (by simp) := rfl

private lemma vecEDSegments_getElem_mid (d : ℕ) (a : List Bool) {j : ℕ} (hj : j < d) :
    (vecEDSegments d a)[j + 1]'(by rw [vecEDSegments_length]; omega) =
      if a.getD j false then charSeg {.zero, .dollar} (by simp)
      else charSeg {.zero, .one, .dollar} (by simp) := by
  unfold vecEDSegments; rw [List.getElem_cons_succ, List.getElem_append_left (by simp [hj])]; simp

private lemma vecEDSegments_getElem_last (d : ℕ) (a : List Bool) :
    (vecEDSegments d a)[d + 1]'(by rw [vecEDSegments_length]; omega) =
      charSeg {.hash, .dollar} (by simp) := by
  unfold vecEDSegments; rw [List.getElem_cons_succ, List.getElem_append_right (by simp)]; simp

private lemma univEDSegments_getElem_zero (d : ℕ) :
    (univEDSegments d)[0]'(by rw [univEDSegments_length]; omega) =
      charSeg {.hash} (by simp) := rfl

private lemma univEDSegments_getElem_mid (d : ℕ) {j : ℕ} (hj : j < d) :
    (univEDSegments d)[j + 1]'(by rw [univEDSegments_length]; omega) =
      charSeg {.zero, .one} (by simp) := by
  unfold univEDSegments; rw [List.getElem_cons_succ, List.getElem_append_left (by simp [hj])]; simp

private lemma univEDSegments_getElem_last (d : ℕ) :
    (univEDSegments d)[d + 1]'(by rw [univEDSegments_length]; omega) =
      charSeg {.hash} (by simp) := by
  unfold univEDSegments; rw [List.getElem_cons_succ, List.getElem_append_right (by simp)]; simp

/-- Single-segment padding gadget `W_pad = { ($^{d+2})^t | 0 ≤ t < r }`. -/
def padEDSegment (d r : ℕ) (hr : 0 < r) : EDSegment FourAlpha where
  strings := (Finset.range r).image (fun t ↦ List.replicate (t * (d + 2)) .dollar)
  nonempty := ⟨[], Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hr, by simp⟩⟩

/-- Fixed separator segment `F = { ($^{d+2})^{r - 1} }`. -/
def sepEDSegment (d r : ℕ) : EDSegment FourAlpha where
  strings := {List.replicate ((r - 1) * (d + 2)) .dollar}
  nonempty := Finset.singleton_nonempty _

/-- Helper: repeat a segment list `k` times. -/
private def repeatList {α : Type*} (k : ℕ) (xs : List α) : List α :=
  (List.replicate k xs).flatten

private lemma repeatList_length {α : Type*} (k : ℕ) (xs : List α) :
    (repeatList k xs).length = k * xs.length := by simp [repeatList]

private lemma repeatList_add {α : Type*} (a b : ℕ) (xs : List α) :
    repeatList (a + b) xs = repeatList a xs ++ repeatList b xs := by
  simp only [repeatList]; rw [List.replicate_add, List.flatten_append]

private lemma repeatUF_append_U_eq (d r k : ℕ) :
    repeatList k (univEDSegments d ++ [sepEDSegment d r]) ++ univEDSegments d =
      univEDSegments d ++ repeatList k ([sepEDSegment d r] ++ univEDSegments d) := by
  induction k with
  | zero => simp [repeatList]
  | succ k ih =>
    have h1 : repeatList (k + 1) (univEDSegments d ++ [sepEDSegment d r]) =
        univEDSegments d ++ [sepEDSegment d r] ++
          repeatList k (univEDSegments d ++ [sepEDSegment d r]) := by
      simp [repeatList, List.replicate_succ, List.append_assoc]
    have h2 : repeatList (k + 1) ([sepEDSegment d r] ++ univEDSegments d) =
        [sepEDSegment d r] ++ univEDSegments d ++
          repeatList k ([sepEDSegment d r] ++ univEDSegments d) := by
      simp [repeatList, List.replicate_succ]
    rw [h1, h2, List.append_assoc, List.append_assoc, ih]
    simp

/-- The 4-letter ED text `T` constructed from `X`, dimension `d`, and query set size `s = |Y|`
(`main.tex:330-332`). -/
def ovToEDText (d : ℕ) (X : List (List Bool)) (s : ℕ) : EDString FourAlpha :=
  if hr : X.length = 0 then
    ⟨[charSeg {.zero} (by simp)]⟩
  else if s = 0 then
    ⟨[charSeg {.zero} (by simp)]⟩
  else if s = 1 then
    ⟨X.flatMap (vecEDSegments d)⟩
  else
    let U := univEDSegments d
    let F := sepEDSegment d X.length
    let W := padEDSegment d X.length (Nat.pos_of_ne_zero hr)
    let leftPart := repeatList (s - 2) (U ++ [F]) ++ U
    let midPart := [W] ++ X.flatMap (vecEDSegments d) ++ [W]
    let rightPart := U ++ repeatList (s - 2) ([F] ++ U)
    ⟨leftPart ++ midPart ++ rightPart⟩

/-- Helper: join patterns with a fixed separator. -/
private def joinWith (sep : List FourAlpha) : List (List FourAlpha) → List FourAlpha
  | [] => []
  | [x] => x
  | x :: y :: rest => x ++ sep ++ joinWith sep (y :: rest)

/-- The single solid query pattern `P` constructed from `Y`, dimension `d`, and text set size
`r = |X|` (`main.tex:330-332`). -/
def ovToEDPattern (d r : ℕ) (Y : List (List Bool)) : List FourAlpha :=
  if r = 0 ∨ Y.length = 0 then
    [.dollar, .dollar]
  else
    joinWith (List.replicate ((r - 1) * (d + 2)) .dollar) (Y.map (encPatVec d))

end Construction

section LanguageProperties

private lemma mem_ed_language_append {A B : List (EDSegment FourAlpha)} {w : List FourAlpha} :
    w ∈ (EDString.mk (A ++ B)).language ↔
      ∃ u ∈ (EDString.mk A).language, ∃ v ∈ (EDString.mk B).language, w = u ++ v := by
  have h : (EDString.mk (A ++ B)).language =
      stringProd (EDString.mk A).language (EDString.mk B).language := by
    simpa [EDString.append_mk] using EDString.language_append (EDString.mk A) (EDString.mk B)
  rw [h, mem_stringProd_iff]

private lemma mem_ed_language_singleton {seg : EDSegment FourAlpha} {w : List FourAlpha} :
    w ∈ (EDString.mk [seg]).language ↔ w ∈ seg.strings := by simp

private lemma mem_ed_language_charSegs {segs : List (EDSegment FourAlpha)}
    (h1 : ∀ seg ∈ segs, ∀ s ∈ seg.strings, s.length = 1) {w : List FourAlpha} :
    w ∈ (EDString.mk segs).language ↔
      ∃ hlen : w.length = segs.length,
        ∀ (i : ℕ) (hi : i < segs.length), [w[i]'(hlen ▸ hi)] ∈ segs[i].strings := by
  induction segs generalizing w with
  | nil => simp [EDString.language_mk_nil]
  | cons seg rest ih =>
    rw [EDString.language_mk_cons, mem_stringProd_iff]
    have hseg1 : ∀ s ∈ seg.strings, s.length = 1 := h1 seg (List.mem_cons_self ..)
    have hrest1 : ∀ s ∈ rest, ∀ t ∈ s.strings, t.length = 1 :=
      fun s hs ↦ h1 s (List.mem_cons_of_mem _ hs)
    constructor
    · rintro ⟨s, hs, v, hv, rfl⟩
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp (hseg1 s hs)
      obtain ⟨hvlen, hvget⟩ := (ih hrest1).mp hv
      refine ⟨by simp [hvlen], fun i hi ↦ ?_⟩
      cases i with
      | zero => simpa using hs
      | succ j => simpa using hvget j (by simpa using hi)
    · rintro ⟨hlen, hget⟩
      cases w with
      | nil => simp at hlen
      | cons c cs =>
        refine ⟨[c], ?_, cs, ?_, rfl⟩
        · have h0 := hget 0 (by simp)
          simp only [List.getElem_cons_zero] at h0; exact h0
        · rw [ih hrest1]
          refine ⟨by simpa using hlen, fun j hj ↦ ?_⟩
          have hs := hget (j + 1) (by simpa using hj)
          simp only [List.getElem_cons_succ] at hs; exact hs

private lemma vecEDSegments_char1 (d : ℕ) (a : List Bool) :
    ∀ seg ∈ vecEDSegments d a, ∀ s ∈ seg.strings, s.length = 1 := by
  intro seg hseg s hs
  simp only [vecEDSegments, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
    or_false] at hseg
  rcases hseg with rfl | ⟨j, _, rfl⟩ | rfl
  · obtain ⟨c, _, rfl⟩ := mem_charSeg_iff.mp hs; rfl
  · split_ifs at hs <;> (obtain ⟨c, _, rfl⟩ := mem_charSeg_iff.mp hs; rfl)
  · obtain ⟨c, _, rfl⟩ := mem_charSeg_iff.mp hs; rfl

private lemma univEDSegments_char1 (d : ℕ) :
    ∀ seg ∈ univEDSegments d, ∀ s ∈ seg.strings, s.length = 1 := by
  intro seg hseg s hs
  simp only [univEDSegments, List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil,
    or_false] at hseg
  rcases hseg with rfl | ⟨_, rfl⟩ | rfl <;> (obtain ⟨c, _, rfl⟩ := mem_charSeg_iff.mp hs; rfl)

private lemma length_of_mem_vecEDSegments {d : ℕ} {a : List Bool} {w : List FourAlpha}
    (hw : w ∈ (EDString.mk (vecEDSegments d a)).language) : w.length = d + 2 := by
  obtain ⟨hlen, _⟩ := (mem_ed_language_charSegs (vecEDSegments_char1 d a)).mp hw
  rw [hlen, vecEDSegments_length]

private lemma length_of_mem_univEDSegments {d : ℕ} {w : List FourAlpha}
    (hw : w ∈ (EDString.mk (univEDSegments d)).language) : w.length = d + 2 := by
  obtain ⟨hlen, _⟩ := (mem_ed_language_charSegs (univEDSegments_char1 d)).mp hw
  rw [hlen, univEDSegments_length]

private lemma dollarBlock_mem_vecEDSegments (d : ℕ) (a : List Bool) :
    dollarBlock d ∈ (EDString.mk (vecEDSegments d a)).language := by
  rw [mem_ed_language_charSegs (vecEDSegments_char1 d a)]
  refine ⟨by rw [vecEDSegments_length]; simp [dollarBlock], fun i hi ↦ ?_⟩
  simp only [dollarBlock, List.getElem_replicate]
  rw [vecEDSegments_length] at hi
  cases i with
  | zero => rw [vecEDSegments_getElem_zero]; simp [charSeg]
  | succ k =>
    by_cases hk : k < d
    · rw [vecEDSegments_getElem_mid d a hk]; split_ifs <;> simp [charSeg]
    · have hkd : k = d := by omega
      subst hkd; rw [vecEDSegments_getElem_last]; simp [charSeg]

private lemma encPatVec_mem_univEDSegments (d : ℕ) (b : List Bool) :
    encPatVec d b ∈ (EDString.mk (univEDSegments d)).language := by
  rw [mem_ed_language_charSegs (univEDSegments_char1 d)]
  refine ⟨by rw [encPatVec_length, univEDSegments_length], fun i hi ↦ ?_⟩
  rw [univEDSegments_length] at hi
  cases i with
  | zero => rw [univEDSegments_getElem_zero, encPatVec_getElem_zero]; simp [charSeg]
  | succ k =>
    by_cases hk : k < d
    · rw [univEDSegments_getElem_mid d hk, encPatVec_getElem_mid d b hk]
      split_ifs <;> simp [charSeg]
    · have hkd : k = d := by omega
      subst hkd; rw [univEDSegments_getElem_last, encPatVec_getElem_last]; simp [charSeg]

private lemma encPatVec_mem_vecEDSegments_iff (d : ℕ) (a b : List Bool) :
    encPatVec d b ∈ (EDString.mk (vecEDSegments d a)).language ↔
      ∀ j < d, a.getD j false = false ∨ b.getD j false = false := by
  rw [mem_ed_language_charSegs (vecEDSegments_char1 d a)]
  have hlen : (encPatVec d b).length = (vecEDSegments d a).length := by
    rw [encPatVec_length, vecEDSegments_length]
  constructor
  · rintro ⟨_, h⟩ j hj
    have hmem := h (j + 1) (by rw [vecEDSegments_length]; omega)
    rw [vecEDSegments_getElem_mid d a hj, encPatVec_getElem_mid d b hj] at hmem
    cases ha : a.getD j false <;> cases hb : b.getD j false
    · left; rfl
    · left; rfl
    · right; rfl
    · simp only [ha, hb, ↓reduceIte, mem_charSeg_iff, Finset.mem_insert,
        Finset.mem_singleton] at hmem
      rcases hmem with ⟨c, rfl | rfl, heq⟩ <;> cases heq
  · intro horth
    refine ⟨hlen, fun i hi ↦ ?_⟩
    rw [vecEDSegments_length] at hi
    cases i with
    | zero => rw [vecEDSegments_getElem_zero, encPatVec_getElem_zero]; simp [charSeg]
    | succ k =>
      by_cases hk : k < d
      · rw [vecEDSegments_getElem_mid d a hk, encPatVec_getElem_mid d b hk]
        rcases horth k hk with ha | hb
        · rw [ha]; simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> simp [charSeg]
        · rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> simp [charSeg]
      · have hkd : k = d := by omega
        subst hkd; rw [vecEDSegments_getElem_last, encPatVec_getElem_last]; simp [charSeg]

private lemma vecEDSegments_zero_mem {d : ℕ} {a : List Bool} {w : List FourAlpha}
    (hw : w ∈ (EDString.mk (vecEDSegments d a)).language) :
    w[0]'(by rw [length_of_mem_vecEDSegments hw]; omega) = .hash ∨
      w[0]'(by rw [length_of_mem_vecEDSegments hw]; omega) = .dollar := by
  obtain ⟨_, h⟩ := (mem_ed_language_charSegs (vecEDSegments_char1 d a)).mp hw
  have h0 := h 0 (by rw [vecEDSegments_length]; omega)
  rw [vecEDSegments_getElem_zero, mem_charSeg_iff] at h0
  obtain ⟨c, hc, heq⟩ := h0
  have hcw : w[0]'(by rw [length_of_mem_vecEDSegments hw]; omega) = c := by simpa using heq
  rw [hcw]; simpa using hc

private lemma univEDSegments_zero_eq {d : ℕ} {w : List FourAlpha}
    (hw : w ∈ (EDString.mk (univEDSegments d)).language) :
    w[0]'(by rw [length_of_mem_univEDSegments hw]; omega) = .hash := by
  obtain ⟨_, h⟩ := (mem_ed_language_charSegs (univEDSegments_char1 d)).mp hw
  have h0 := h 0 (by rw [univEDSegments_length]; omega)
  rw [univEDSegments_getElem_zero, mem_charSeg_iff] at h0
  obtain ⟨c, hc, heq⟩ := h0
  have hcw : w[0]'(by rw [length_of_mem_univEDSegments hw]; omega) = c := by simpa using heq
  rw [hcw]; simpa using hc

private lemma vecEDSegments_interior_ne_hash {d : ℕ} {a : List Bool} {w : List FourAlpha}
    (hw : w ∈ (EDString.mk (vecEDSegments d a)).language) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ d) :
    w[j]'(by rw [length_of_mem_vecEDSegments hw]; omega) ≠ .hash := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨_, h⟩ := (mem_ed_language_charSegs (vecEDSegments_char1 d a)).mp hw
  have hk := h (k + 1) (by rw [vecEDSegments_length]; omega)
  rw [vecEDSegments_getElem_mid d a (by omega)] at hk
  split_ifs at hk <;>
    (obtain ⟨c, hc, heq⟩ := mem_charSeg_iff.mp hk
     have hcw : w[k + 1]'(by rw [length_of_mem_vecEDSegments hw]; omega) = c := by simpa using heq
     rw [hcw]; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
     rcases hc with rfl | rfl | rfl <;> decide)

private lemma univEDSegments_interior_ne_hash {d : ℕ} {w : List FourAlpha}
    (hw : w ∈ (EDString.mk (univEDSegments d)).language) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ d) :
    w[j]'(by rw [length_of_mem_univEDSegments hw]; omega) ≠ .hash := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨_, h⟩ := (mem_ed_language_charSegs (univEDSegments_char1 d)).mp hw
  have hk := h (k + 1) (by rw [univEDSegments_length]; omega)
  rw [univEDSegments_getElem_mid d (by omega), mem_charSeg_iff] at hk
  obtain ⟨c, hc, heq⟩ := hk
  have hcw : w[k + 1]'(by rw [length_of_mem_univEDSegments hw]; omega) = c := by simpa using heq
  rw [hcw]; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl <;> decide

/-- A well-behaved chunk is either a `(d + 2)`-length block starting with `#` or `$` with no `#`
in positions `1..d`, or a dollar-only string. -/
private def IsChunk (d : ℕ) (c : List FourAlpha) : Prop :=
  (∃ hlen : c.length = d + 2,
    (c[0]'(by omega) = .hash ∨ c[0]'(by omega) = .dollar) ∧
    (∀ j, (hj1 : 1 ≤ j) → (hj2 : j ≤ d) → c[j]'(by omega) ≠ .hash)) ∨
  (∀ x ∈ c, x = .dollar)

private def chunkStart (cs : List (List FourAlpha)) (idx : ℕ) : ℕ :=
  ((cs.take idx).map List.length).sum

private lemma chunkStart_succ {cs : List (List FourAlpha)} {idx : ℕ} (h : idx < cs.length) :
    chunkStart cs (idx + 1) = chunkStart cs idx + cs[idx].length := by
  simp only [chunkStart, List.take_succ_eq_append_getElem h, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]

private lemma chunkStart_mono {cs : List (List FourAlpha)} {i j : ℕ} (hij : i ≤ j) :
    chunkStart cs i ≤ chunkStart cs j := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    by_cases hlt : m < cs.length
    · rw [chunkStart_succ hlt]; omega
    · have : cs.take (m + 1) = cs.take m := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      simp only [chunkStart, this]; exact ih

private lemma slice_flatten_eq {cs : List (List FourAlpha)} {idx : ℕ} (h : idx < cs.length) :
    (cs.flatten.drop (chunkStart cs idx)).take cs[idx].length = cs[idx] := by
  have hsplit : cs = cs.take idx ++ [cs[idx]] ++ cs.drop (idx + 1) := by
    have hdrop : cs.drop idx = cs[idx] :: cs.drop (idx + 1) := List.drop_eq_getElem_cons h
    rw [List.append_assoc, List.singleton_append, ← hdrop, List.take_append_drop]
  have hflat : cs.flatten =
      (cs.take idx).flatten ++ (cs[idx] ++ (cs.drop (idx + 1)).flatten) := by
    calc cs.flatten = (cs.take idx ++ [cs[idx]] ++ cs.drop (idx + 1)).flatten :=
          congrArg List.flatten hsplit
      _ = (cs.take idx).flatten ++ (cs[idx] ++ (cs.drop (idx + 1)).flatten) := by
          rw [List.flatten_append, List.flatten_append, List.flatten_singleton, List.append_assoc]
  have hlen : (cs.take idx).flatten.length = chunkStart cs idx := by
    simp [chunkStart, List.length_flatten]
  rw [hflat, ← hlen, List.drop_left, List.take_left]

private lemma exists_chunk_of_lt {cs : List (List FourAlpha)} {p : ℕ}
    (hp : p < cs.flatten.length) :
    ∃ idx, ∃ h : idx < cs.length,
      chunkStart cs idx ≤ p ∧ p < chunkStart cs idx + cs[idx].length := by
  induction cs generalizing p with
  | nil => simp at hp
  | cons c rest ih =>
    simp only [List.flatten_cons, List.length_append] at hp
    by_cases hpc : p < c.length
    · exact ⟨0, by simp, by simp [chunkStart], by simpa [chunkStart] using hpc⟩
    · obtain ⟨idx, hidx, hlo, hhi⟩ := ih (p := p - c.length) (by omega)
      have hst : chunkStart (c :: rest) (idx + 1) = c.length + chunkStart rest idx := by
        simp [chunkStart]
      exact ⟨idx + 1, by simpa using hidx, by rw [hst]; omega,
        by rw [hst]; simp only [List.getElem_cons_succ]; omega⟩

/-- Core alignment lemma: when `d ≥ 1`, any occurrence of `encPatVec d b` in `cs.flatten` (where
every chunk satisfies `IsChunk d`) aligns with the exact start of some chunk `cs[idx]`. -/
private lemma align_encPatVec_of_chunks {d : ℕ} (hd : 1 ≤ d) {cs : List (List FourAlpha)}
    (hcs : ∀ c ∈ cs, IsChunk d c) {b : List Bool} {p : ℕ}
    (hlen : p + (d + 2) ≤ cs.flatten.length)
    (hmatch : (cs.flatten.drop p).take (d + 2) = encPatVec d b) :
    ∃ idx, ∃ h : idx < cs.length, p = chunkStart cs idx ∧ cs[idx] = encPatVec d b := by
  obtain ⟨idx, hidx, hlo, hhi⟩ := exists_chunk_of_lt (by omega : p < cs.flatten.length)
  have hget_p : cs.flatten[p]'(by omega) = .hash := by
    have h0 := congrArg (fun l : List FourAlpha ↦ l[0]?) hmatch
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero,
      List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by rw [encPatVec_length]; omega),
      encPatVec_getElem_zero, Option.some.injEq] at h0
    exact h0
  have hget_p1 : cs.flatten[p + 1]'(by omega) = if b.getD 0 false then .one else .zero := by
    have h1 := congrArg (fun l : List FourAlpha ↦ l[1]?) hmatch
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by rw [encPatVec_length]; omega),
      encPatVec_getElem_mid d b (by omega), Option.some.injEq] at h1
    exact h1
  have hget_c : cs[idx][p - chunkStart cs idx]'(by omega) = .hash := by
    have hs := congrArg (fun l : List FourAlpha ↦ l[p - chunkStart cs idx]?)
      (slice_flatten_eq hidx)
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' hlo,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.some.injEq] at hs
    rw [← hs, hget_p]
  rcases hcs cs[idx] (List.getElem_mem hidx) with ⟨hclen, _, hcint⟩ | hcdol
  · have hoff : p - chunkStart cs idx = 0 ∨ p - chunkStart cs idx = d + 1 := by
      by_contra hne; push Not at hne
      exact hcint (p - chunkStart cs idx) (by omega) (by omega) hget_c
    rcases hoff with hoff0 | hoffend
    · have hp_eq : p = chunkStart cs idx := by omega
      refine ⟨idx, hidx, hp_eq, ?_⟩
      have hs := slice_flatten_eq hidx; rw [hclen, ← hp_eq, hmatch] at hs; exact hs.symm
    · have hp1_eq : p + 1 = chunkStart cs (idx + 1) := by rw [chunkStart_succ hidx]; omega
      obtain ⟨idx', hidx', hlo', hhi'⟩ :=
        exists_chunk_of_lt (by omega : p + 1 < cs.flatten.length)
      have hoff' : p + 1 = chunkStart cs idx' := by
        rcases (by omega : idx' ≤ idx ∨ idx + 1 ≤ idx') with hle | hge
        · have h1 := chunkStart_mono (cs := cs) (by omega : idx' + 1 ≤ idx + 1)
          rw [chunkStart_succ hidx'] at h1; omega
        · have h1 := chunkStart_mono (cs := cs) hge; omega
      have hget0 : cs[idx'][0]'(by omega) = cs.flatten[p + 1]'(by omega) := by
        have hs := congrArg (fun l : List FourAlpha ↦ l[0]?) (slice_flatten_eq hidx')
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero, ← hoff',
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
          Option.some.injEq] at hs
        exact hs.symm
      rw [hget_p1] at hget0
      rcases hcs cs[idx'] (List.getElem_mem hidx') with ⟨_, h0', _⟩ | hdol'
      · rcases h0' with h0' | h0' <;> (rw [h0'] at hget0; split_ifs at hget0)
      · have h0' := hdol' (cs[idx'][0]'(by omega)) (List.getElem_mem (by omega))
        rw [h0'] at hget0; split_ifs at hget0
  · have hdol := hcdol (cs[idx][p - chunkStart cs idx]'(by omega)) (List.getElem_mem (by omega))
    rw [hget_c] at hdol; cases hdol

private lemma mem_xBlock_iff (d : ℕ) (X : List (List Bool)) (w : List FourAlpha) :
    w ∈ (EDString.mk (X.flatMap (vecEDSegments d))).language ↔
      ∃ ws : List (List FourAlpha), ∃ hlen : ws.length = X.length,
        (∀ (i : ℕ) (hi : i < X.length),
          ws[i]'(hlen ▸ hi) ∈ (EDString.mk (vecEDSegments d X[i])).language) ∧
        w = ws.flatten := by
  induction X generalizing w with
  | nil => simp [EDString.language_mk_nil]
  | cons a rest ih =>
    rw [List.flatMap_cons, mem_ed_language_append]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨ws, hlen, hws, rfl⟩ := (ih v).mp hv
      refine ⟨u :: ws, by simp [hlen], fun i hi ↦ ?_, rfl⟩
      cases i with
      | zero => simpa using hu
      | succ j => simpa using hws j (by simpa using hi)
    · rintro ⟨ws, hlen, hws, rfl⟩
      cases ws with
      | nil => simp at hlen
      | cons u restW =>
        refine ⟨u, ?_, restW.flatten, ?_, rfl⟩
        · have h0 := hws 0 (by simp)
          simp only [List.getElem_cons_zero] at h0; exact h0
        · rw [ih]
          refine ⟨restW, by simpa using hlen, fun j hj ↦ ?_, rfl⟩
          have hs := hws (j + 1) (by simpa using hj)
          simp only [List.getElem_cons_succ] at hs; exact hs

private lemma length_of_mem_xBlock {d : ℕ} {X : List (List Bool)} {w : List FourAlpha}
    (hw : w ∈ (EDString.mk (X.flatMap (vecEDSegments d))).language) :
    w.length = X.length * (d + 2) := by
  obtain ⟨ws, hlen, hws, rfl⟩ := (mem_xBlock_iff d X w).mp hw
  rw [List.length_flatten]
  have hmap : ws.map List.length = List.replicate X.length (d + 2) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i _ h₂
      simp only [List.getElem_map, List.getElem_replicate]
      exact length_of_mem_vecEDSegments (hws i (by simpa using h₂))
  rw [hmap, List.sum_replicate, smul_eq_mul]

private lemma mem_repeatUF_iff (d r k : ℕ) (w : List FourAlpha) :
    w ∈ (EDString.mk (repeatList k (univEDSegments d ++ [sepEDSegment d r]))).language ↔
      ∃ cs : List (List FourAlpha), ∃ hlen : cs.length = 2 * k,
        (∀ (i : ℕ) (hi : i < 2 * k),
          if i % 2 = 0 then cs[i]'(hlen ▸ hi) ∈ (EDString.mk (univEDSegments d)).language
          else cs[i]'(hlen ▸ hi) = List.replicate ((r - 1) * (d + 2)) .dollar) ∧
        w = cs.flatten := by
  induction k generalizing w with
  | zero => simp [repeatList, EDString.language_mk_nil]
  | succ k ih =>
    have hrep : repeatList (k + 1) (univEDSegments d ++ [sepEDSegment d r]) =
        (univEDSegments d ++ [sepEDSegment d r]) ++
          repeatList k (univEDSegments d ++ [sepEDSegment d r]) := by
      simp [repeatList, List.replicate_succ]
    rw [hrep, mem_ed_language_append]
    constructor
    · rintro ⟨uv, huv, v, hv, rfl⟩
      obtain ⟨u, hu, f, hf, rfl⟩ := mem_ed_language_append.mp huv
      rw [mem_ed_language_singleton, sepEDSegment, Finset.mem_singleton] at hf
      obtain ⟨cs, hlen, hcs, rfl⟩ := (ih v).mp hv
      refine ⟨u :: f :: cs, by simp [hlen]; omega, fun i hi ↦ ?_, by simp [List.append_assoc]⟩
      rcases i with _ | _ | j
      · simpa using hu
      · simpa using hf
      · have hmod : (j + 2) % 2 = j % 2 := by omega
        simpa [hmod] using hcs j (by omega)
    · rintro ⟨cs, hlen, hcs, rfl⟩
      rcases cs with _ | ⟨u, _ | ⟨f, rest⟩⟩
      · simp at hlen
      · simp at hlen; omega
      · refine ⟨u ++ f,
          mem_ed_language_append.mpr ⟨u, by simpa using hcs 0 (by omega), f, ?_, rfl⟩,
          rest.flatten, ?_, by simp [List.append_assoc]⟩
        · rw [mem_ed_language_singleton, sepEDSegment, Finset.mem_singleton]
          simpa using hcs 1 (by omega)
        · rw [ih]
          refine ⟨rest, by simp at hlen; omega, fun j hj ↦ ?_, rfl⟩
          have hmod : (j + 2) % 2 = j % 2 := by omega
          simpa [hmod] using hcs (j + 2) (by omega)

private lemma mem_repeatFU_iff (d r k : ℕ) (w : List FourAlpha) :
    w ∈ (EDString.mk (repeatList k ([sepEDSegment d r] ++ univEDSegments d))).language ↔
      ∃ cs : List (List FourAlpha), ∃ hlen : cs.length = 2 * k,
        (∀ (i : ℕ) (hi : i < 2 * k),
          if i % 2 = 0 then cs[i]'(hlen ▸ hi) = List.replicate ((r - 1) * (d + 2)) .dollar
          else cs[i]'(hlen ▸ hi) ∈ (EDString.mk (univEDSegments d)).language) ∧
        w = cs.flatten := by
  induction k generalizing w with
  | zero => simp [repeatList, EDString.language_mk_nil]
  | succ k ih =>
    have hrep : repeatList (k + 1) ([sepEDSegment d r] ++ univEDSegments d) =
        ([sepEDSegment d r] ++ univEDSegments d) ++
          repeatList k ([sepEDSegment d r] ++ univEDSegments d) := by
      simp [repeatList, List.replicate_succ]
    rw [hrep, mem_ed_language_append]
    constructor
    · rintro ⟨fu, hfu, v, hv, rfl⟩
      obtain ⟨f, hf, u, hu, rfl⟩ := mem_ed_language_append.mp hfu
      rw [mem_ed_language_singleton, sepEDSegment, Finset.mem_singleton] at hf
      obtain ⟨cs, hlen, hcs, rfl⟩ := (ih v).mp hv
      refine ⟨f :: u :: cs, by simp [hlen]; omega, fun i hi ↦ ?_, by simp [List.append_assoc]⟩
      rcases i with _ | _ | j
      · simpa using hf
      · simpa using hu
      · have hmod : (j + 2) % 2 = j % 2 := by omega
        simpa [hmod] using hcs j (by omega)
    · rintro ⟨cs, hlen, hcs, rfl⟩
      rcases cs with _ | ⟨f, _ | ⟨u, rest⟩⟩
      · simp at hlen
      · simp at hlen; omega
      · refine ⟨f ++ u,
          mem_ed_language_append.mpr ⟨f, ?_, u, by simpa using hcs 1 (by omega), rfl⟩,
          rest.flatten, ?_, by simp [List.append_assoc]⟩
        · rw [mem_ed_language_singleton, sepEDSegment, Finset.mem_singleton]
          simpa using hcs 0 (by omega)
        · rw [ih]
          refine ⟨rest, by simp at hlen; omega, fun j hj ↦ ?_, rfl⟩
          have hmod : (j + 2) % 2 = j % 2 := by omega
          simpa [hmod] using hcs (j + 2) (by omega)

private lemma joinWith_length {sep : List FourAlpha} {xs : List (List FourAlpha)} {L : ℕ}
    (hne : 0 < xs.length) (hL : ∀ x ∈ xs, x.length = L) :
    (joinWith sep xs).length = xs.length * L + (xs.length - 1) * sep.length := by
  induction xs with
  | nil => simp at hne
  | cons x rest ih =>
    cases rest with
    | nil => simp [joinWith, hL x (List.mem_cons_self ..)]
    | cons y rest' =>
      have hih := ih (by simp) (fun z hz ↦ hL z (List.mem_cons_of_mem _ hz))
      have hx := hL x (List.mem_cons_self ..)
      simp only [joinWith, List.length_append, hx, hih, List.length_cons, Nat.add_sub_cancel]
      ring

private lemma joinWith_slice {sep : List FourAlpha} {xs : List (List FourAlpha)} {L : ℕ}
    (hL : ∀ x ∈ xs, x.length = L) {j : ℕ} (hj : j < xs.length) :
    ((joinWith sep xs).drop (j * (L + sep.length))).take L = xs[j] := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x rest ih =>
    cases rest with
    | nil =>
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0; simp [joinWith, ← hL x (List.mem_cons_self ..)]
    | cons y rest' =>
      have hx := hL x (List.mem_cons_self ..)
      cases j with
      | zero =>
        simp only [Nat.zero_mul, List.drop_zero, joinWith, List.append_assoc,
          List.getElem_cons_zero]
        rw [← hx, List.take_left]
      | succ j' =>
        simp only [joinWith, List.append_assoc, List.getElem_cons_succ]
        have hstep : (j' + 1) * (L + sep.length) =
            x.length + (sep.length + j' * (L + sep.length)) := by rw [hx]; ring
        rw [hstep, ← List.drop_drop, List.drop_left, ← List.drop_drop, List.drop_left]
        exact ih (fun z hz ↦ hL z (List.mem_cons_of_mem _ hz)) (by simpa using hj)

private lemma joinWith_split {sep : List FourAlpha} {xs : List (List FourAlpha)} {j : ℕ}
    (hj : j < xs.length) :
    joinWith sep xs =
      (if j = 0 then [] else joinWith sep (xs.take j) ++ sep) ++
        xs[j] ++
      (if j + 1 = xs.length then [] else sep ++ joinWith sep (xs.drop (j + 1))) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x rest ih =>
    cases rest with
    | nil =>
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0; simp [joinWith]
    | cons y rest' =>
      cases j with
      | zero => simp [joinWith]
      | succ j' =>
        have hih := ih (j := j') (by simpa using hj)
        simp only [joinWith, List.getElem_cons_succ, List.length_cons, Nat.add_right_cancel_iff]
        have hne : j' + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        rw [hih]
        cases j' with
        | zero => simp [joinWith, List.append_assoc, List.length_eq_zero_iff, eq_comm]
        | succ k =>
          have htake : (x :: y :: rest').take (k + 2) = x :: (y :: rest').take (k + 1) := rfl
          have hne : (y :: rest').take (k + 1) ≠ [] := by simp
          obtain ⟨h0, t0, ht0⟩ := List.exists_cons_of_ne_nil hne
          have hjw : joinWith sep (x :: (y :: rest').take (k + 1)) =
              x ++ sep ++ joinWith sep ((y :: rest').take (k + 1)) := by rw [ht0]; rfl
          rw [htake, hjw]; simp [List.append_assoc]

private lemma joinWith_mem_altUF (d r k : ℕ) (vs : List (List Bool)) (hvs : vs.length = k + 1) :
    joinWith (List.replicate ((r - 1) * (d + 2)) .dollar) (vs.map (encPatVec d)) ∈
      (EDString.mk (repeatList k (univEDSegments d ++ [sepEDSegment d r]) ++
        univEDSegments d)).language := by
  induction k generalizing vs with
  | zero =>
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hvs
    simpa [repeatList, joinWith] using encPatVec_mem_univEDSegments d b
  | succ k ih =>
    rcases vs with _ | ⟨b, rest⟩
    · simp at hvs
    · have hrest : rest.length = k + 1 := by simpa using hvs
      have hrest_ne : rest ≠ [] := by rintro rfl; cases hrest
      obtain ⟨b', rest', rfl⟩ := List.exists_cons_of_ne_nil hrest_ne
      have hrep : repeatList (k + 1) (univEDSegments d ++ [sepEDSegment d r]) ++ univEDSegments d =
          (univEDSegments d ++ [sepEDSegment d r]) ++
            (repeatList k (univEDSegments d ++ [sepEDSegment d r]) ++ univEDSegments d) := by
        simp [repeatList, List.replicate_succ, List.append_assoc]
      rw [hrep, mem_ed_language_append]
      refine ⟨encPatVec d b ++ List.replicate ((r - 1) * (d + 2)) .dollar,
        mem_ed_language_append.mpr ⟨encPatVec d b, encPatVec_mem_univEDSegments d b,
          List.replicate ((r - 1) * (d + 2)) .dollar,
          mem_ed_language_singleton.mpr (Finset.mem_singleton_self _), rfl⟩,
        joinWith (List.replicate ((r - 1) * (d + 2)) .dollar) ((b' :: rest').map (encPatVec d)),
        ih (b' :: rest') hrest, by simp only [List.map_cons, joinWith, List.append_assoc]⟩

private lemma joinWith_isSuffix_leftPart (d r s : ℕ) (hs : 2 ≤ s) (Y : List (List Bool))
    (hY : Y.length = s) {j : ℕ} (hj : j < s) :
    ∃ w ∈ (EDString.mk (repeatList (s - 2) (univEDSegments d ++ [sepEDSegment d r]) ++
        univEDSegments d)).language,
      (if j = 0 then [] else
        joinWith (List.replicate ((r - 1) * (d + 2)) .dollar)
          ((Y.map (encPatVec d)).take j)) <:+ w := by
  by_cases hj0 : j = 0
  · subst hj0
    obtain ⟨w, hw⟩ := (EDString.mk (repeatList (s - 2) (univEDSegments d ++ [sepEDSegment d r]) ++
      univEDSegments d)).language_nonempty
    exact ⟨w, hw, by simp⟩
  · simp only [hj0, ↓reduceIte]
    have hrep : repeatList (s - 2) (univEDSegments d ++ [sepEDSegment d r]) ++ univEDSegments d =
        repeatList (s - 1 - j) (univEDSegments d ++ [sepEDSegment d r]) ++
          (repeatList (j - 1) (univEDSegments d ++ [sepEDSegment d r]) ++ univEDSegments d) := by
      have hsplit : s - 2 = (s - 1 - j) + (j - 1) := by omega
      rw [hsplit, repeatList_add, List.append_assoc]
    rw [hrep]
    obtain ⟨u, hu⟩ := (EDString.mk (repeatList (s - 1 - j)
      (univEDSegments d ++ [sepEDSegment d r]))).language_nonempty
    have hv := joinWith_mem_altUF d r (j - 1) (Y.take j) (by simp [hY]; omega)
    rw [List.map_take] at hv
    exact ⟨u ++ joinWith (List.replicate ((r - 1) * (d + 2)) .dollar)
        ((Y.map (encPatVec d)).take j),
      mem_ed_language_append.mpr ⟨u, hu, _, hv, rfl⟩, List.suffix_append _ _⟩

private lemma joinWith_isPrefix_rightPart (d r s : ℕ) (hs : 2 ≤ s) (Y : List (List Bool))
    (hY : Y.length = s) {j : ℕ} (hj : j < s) :
    ∃ w ∈ (EDString.mk (univEDSegments d ++
        repeatList (s - 2) ([sepEDSegment d r] ++ univEDSegments d))).language,
      (if j + 1 = s then [] else
        joinWith (List.replicate ((r - 1) * (d + 2)) .dollar)
          ((Y.map (encPatVec d)).drop (j + 1))) <+: w := by
  by_cases hje : j + 1 = s
  · simp only [hje, ↓reduceIte]
    obtain ⟨w, hw⟩ := (EDString.mk (univEDSegments d ++
      repeatList (s - 2) ([sepEDSegment d r] ++ univEDSegments d))).language_nonempty
    exact ⟨w, hw, List.nil_prefix⟩
  · simp only [hje, ↓reduceIte]
    set m := s - 1 - j
    have hrep : univEDSegments d ++ repeatList (s - 2) ([sepEDSegment d r] ++ univEDSegments d) =
        (univEDSegments d ++ repeatList (m - 1) ([sepEDSegment d r] ++ univEDSegments d)) ++
          repeatList j ([sepEDSegment d r] ++ univEDSegments d) := by
      have hsplit : s - 2 = (m - 1) + j := by omega
      rw [hsplit, repeatList_add, List.append_assoc]
    rw [hrep]
    obtain ⟨v, hv⟩ := (EDString.mk (repeatList j
      ([sepEDSegment d r] ++ univEDSegments d))).language_nonempty
    have hu := joinWith_mem_altUF d r (m - 1) (Y.drop (j + 1)) (by simp [hY]; omega)
    rw [repeatUF_append_U_eq, List.map_drop] at hu
    exact ⟨joinWith (List.replicate ((r - 1) * (d + 2)) .dollar)
        ((Y.map (encPatVec d)).drop (j + 1)) ++ v,
      mem_ed_language_append.mpr ⟨_, hu, v, hv, rfl⟩, List.prefix_append _ _⟩

/-- Exact equivalence for Theorem 7 (`main.tex:330-332`): when every vector in `X` has length at
most `d`, `ovToEDPattern d X.length Y` occurs in `ovToEDText d X Y.length` iff `(X, Y) ∈ OV`. -/
theorem ovToED_occurs_iff (d : ℕ) (X Y : List (List Bool))
    (hX : ∀ a ∈ X, a.length ≤ d) :
    (ovToEDText d X Y.length).Occurs (ovToEDPattern d X.length Y) ↔ (X, Y) ∈ OV := by
  have horth_iff : ∀ a ∈ X, ∀ b : List Bool,
      (∀ j < d, a.getD j false = false ∨ b.getD j false = false) ↔ OV.Orthogonal a b := by
    intro a ha b
    rw [OV.orthogonal_iff_forall_lt]
    exact ⟨fun h j hj ↦ h j (hj.trans_le (hX a ha)), fun h j _ ↦
      if hj' : j < a.length then h j hj'
      else Or.inl (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hj')]; rfl)⟩
  by_cases hr0 : X.length = 0
  · have hXnil : X = [] := List.eq_nil_of_length_eq_zero hr0
    subst hXnil
    simp only [ovToEDText, ovToEDPattern, List.length_nil, ↓reduceDIte, true_or, ↓reduceIte,
      OV, Set.mem_ofPred_eq, List.not_mem_nil, false_and, exists_false, iff_false]
    rintro ⟨w, hw, hinf⟩
    obtain ⟨c, _, rfl⟩ := mem_charSeg_iff.mp (mem_ed_language_singleton.mp hw)
    have hle := hinf.length_le; simp at hle
  · by_cases hs0 : Y.length = 0
    · have hYnil : Y = [] := List.eq_nil_of_length_eq_zero hs0
      subst hYnil
      simp only [ovToEDText, ovToEDPattern, hr0, ↓reduceDIte, List.length_nil, ↓reduceIte,
        or_true, OV, Set.mem_ofPred_eq, List.not_mem_nil, false_and, exists_false, and_false,
        iff_false]
      rintro ⟨w, hw, hinf⟩
      obtain ⟨c, _, rfl⟩ := mem_charSeg_iff.mp (mem_ed_language_singleton.mp hw)
      have hle := hinf.length_le; simp at hle
    · have hrpos : 0 < X.length := Nat.pos_of_ne_zero hr0
      have hspos : 0 < Y.length := Nat.pos_of_ne_zero hs0
      by_cases hs1 : Y.length = 1
      · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hs1
        have h10 : (1 : ℕ) ≠ 0 := Nat.one_ne_zero
        simp only [ovToEDText, ovToEDPattern, hr0, ↓reduceDIte, List.length_singleton, h10,
          ↓reduceIte, or_self, List.map_singleton, joinWith,
          OV, Set.mem_ofPred_eq, List.mem_singleton, exists_eq_left]
        constructor
        · rintro ⟨w, hw, hinf⟩
          by_cases hd0 : d = 0
          · subst hd0
            obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos hrpos
            exact ⟨a, ha, (horth_iff a ha b).mp (fun j hj ↦ by omega)⟩
          · obtain ⟨ws, hlen, hws, rfl⟩ := (mem_xBlock_iff d X w).mp hw
            obtain ⟨pre, suf, hps⟩ := hinf
            have hchunk : ∀ c ∈ ws, IsChunk d c := by
              intro c hc
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
              have hwi := hws i (by omega)
              exact Or.inl ⟨length_of_mem_vecEDSegments hwi, vecEDSegments_zero_mem hwi,
                fun j hj1 hj2 ↦ vecEDSegments_interior_ne_hash hwi hj1 hj2⟩
            have hmatch : (ws.flatten.drop pre.length).take (d + 2) = encPatVec d b := by
              rw [← hps, List.append_assoc, List.drop_left, ← encPatVec_length d b, List.take_left]
            have hplen : pre.length + (d + 2) ≤ ws.flatten.length := by
              have := congrArg List.length hps
              rw [List.length_append, List.length_append, encPatVec_length] at this; omega
            obtain ⟨idx, hidx, _, hceq⟩ :=
              align_encPatVec_of_chunks (by omega) hchunk hplen hmatch
            have hmem : encPatVec d b ∈ (EDString.mk (vecEDSegments d X[idx])).language := by
              rw [← hceq]; exact hws idx (by omega)
            exact ⟨X[idx]'(by omega), List.getElem_mem (by omega),
              (horth_iff _ (List.getElem_mem (by omega)) b).mp
                ((encPatVec_mem_vecEDSegments_iff d _ b).mp hmem)⟩
        · rintro ⟨a, ha, horth⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
          let ws : List (List FourAlpha) := (List.finRange X.length).map fun k ↦
            if k.val = i then encPatVec d b else dollarBlock d
          have hmem : ws.flatten ∈ (EDString.mk (X.flatMap (vecEDSegments d))).language := by
            rw [mem_xBlock_iff]
            refine ⟨ws, by simp [ws], fun k hk ↦ ?_, rfl⟩
            simp only [ws, List.getElem_map, List.getElem_finRange]
            split_ifs with hki
            · simp only [Fin.val_cast] at hki; subst hki
              exact (encPatVec_mem_vecEDSegments_iff d X[k] b).mpr
                ((horth_iff _ (List.getElem_mem hk) b).mpr horth)
            · exact dollarBlock_mem_vecEDSegments d X[k]
          refine ⟨ws.flatten, hmem, ?_⟩
          have hslice := slice_flatten_eq (cs := ws) (idx := i) (by simp [ws, hi])
          have hwi : ws[i]'(by simp [ws, hi]) = encPatVec d b := by simp [ws]
          rw [hwi] at hslice; rw [← hslice]
          exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
      · have hs2 : 2 ≤ Y.length := by omega
        simp only [ovToEDText, ovToEDPattern, hr0, ↓reduceDIte, hs0, hs1, ↓reduceIte, or_self]
        set r := X.length
        set s := Y.length
        set sep : List FourAlpha := List.replicate ((r - 1) * (d + 2)) FourAlpha.dollar
        constructor
        · rintro ⟨w, hw, hinf⟩
          by_cases hd0 : d = 0
          · subst hd0
            obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos hrpos
            obtain ⟨b, hb⟩ := List.exists_mem_of_length_pos hspos
            exact ⟨a, ha, b, hb, (horth_iff a ha b).mp (fun j hj ↦ by omega)⟩
          · obtain ⟨wLM, hwLM, wR, hwR, rfl⟩ := mem_ed_language_append.mp hw
            obtain ⟨wL, hwL, wM, hwM, rfl⟩ := mem_ed_language_append.mp hwLM
            obtain ⟨wL1, hwL1, wLu, hwLu, rfl⟩ := mem_ed_language_append.mp hwL
            obtain ⟨wMP, hwMP, wPadR, hwPadR, rfl⟩ := mem_ed_language_append.mp hwM
            obtain ⟨wPadL, hwPadL, wX, hwX, rfl⟩ := mem_ed_language_append.mp hwMP
            obtain ⟨wRu, hwRu, wR2, hwR2, rfl⟩ := mem_ed_language_append.mp hwR
            obtain ⟨csL1, hlenL1, hcsL1, rfl⟩ := (mem_repeatUF_iff d r (s - 2) wL1).mp hwL1
            obtain ⟨csX, hlenX, hcsX, rfl⟩ := (mem_xBlock_iff d X wX).mp hwX
            obtain ⟨csR2, hlenR2, hcsR2, rfl⟩ := (mem_repeatFU_iff d r (s - 2) wR2).mp hwR2
            rw [mem_ed_language_singleton] at hwPadL hwPadR
            simp only [padEDSegment, Finset.mem_image, Finset.mem_range] at hwPadL hwPadR
            obtain ⟨tL, _, rfl⟩ := hwPadL
            obtain ⟨tR, _, rfl⟩ := hwPadR
            let cs : List (List FourAlpha) :=
              csL1 ++ [wLu, List.replicate (tL * (d + 2)) FourAlpha.dollar] ++ csX ++
                [List.replicate (tR * (d + 2)) FourAlpha.dollar, wRu] ++ csR2
            have hflat : cs.flatten =
                ((csL1.flatten ++ wLu) ++
                  ((List.replicate (tL * (d + 2)) FourAlpha.dollar ++ csX.flatten) ++
                    List.replicate (tR * (d + 2)) FourAlpha.dollar)) ++ (wRu ++ csR2.flatten) := by
              simp [cs, List.append_assoc]
            rw [← hflat] at hinf
            have hcs_chunk : ∀ c ∈ cs, IsChunk d c := by
              intro c hc
              simp only [cs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with ((((hc | rfl | rfl) | hc) | rfl | rfl) | hc)
              · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
                have hspec := hcsL1 k (by omega)
                split_ifs at hspec
                · exact Or.inl ⟨length_of_mem_univEDSegments hspec,
                    Or.inl (univEDSegments_zero_eq hspec),
                    fun j hj1 hj2 ↦ univEDSegments_interior_ne_hash hspec hj1 hj2⟩
                · exact Or.inr fun x hx ↦ List.eq_of_mem_replicate (hspec ▸ hx)
              · exact Or.inl ⟨length_of_mem_univEDSegments hwLu,
                  Or.inl (univEDSegments_zero_eq hwLu),
                  fun j hj1 hj2 ↦ univEDSegments_interior_ne_hash hwLu hj1 hj2⟩
              · exact Or.inr fun x hx ↦ List.eq_of_mem_replicate hx
              · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
                have hspec := hcsX k (by omega)
                exact Or.inl ⟨length_of_mem_vecEDSegments hspec, vecEDSegments_zero_mem hspec,
                  fun j hj1 hj2 ↦ vecEDSegments_interior_ne_hash hspec hj1 hj2⟩
              · exact Or.inr fun x hx ↦ List.eq_of_mem_replicate hx
              · exact Or.inl ⟨length_of_mem_univEDSegments hwRu,
                  Or.inl (univEDSegments_zero_eq hwRu),
                  fun j hj1 hj2 ↦ univEDSegments_interior_ne_hash hwRu hj1 hj2⟩
              · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
                have hspec := hcsR2 k (by omega)
                split_ifs at hspec
                · exact Or.inr fun x hx ↦ List.eq_of_mem_replicate (hspec ▸ hx)
                · exact Or.inl ⟨length_of_mem_univEDSegments hspec,
                    Or.inl (univEDSegments_zero_eq hspec),
                    fun j hj1 hj2 ↦ univEDSegments_interior_ne_hash hspec hj1 hj2⟩
            obtain ⟨pre, suf, hps⟩ := hinf
            have hP_len : (joinWith sep (Y.map (encPatVec d))).length =
                s * (d + 2) + (s - 1) * ((r - 1) * (d + 2)) := by
              rw [joinWith_length (L := d + 2) (by simp; omega)]
              · simp [sep, s]
              · intro x hx; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; exact encPatVec_length d b
            have halign : ∀ j : Fin s,
                ∃ idx : ℕ, ∃ h : idx < cs.length,
                  pre.length + j.val * (r * (d + 2)) = chunkStart cs idx ∧
                    cs[idx] = encPatVec d Y[j.val] := by
              intro j
              have hstep : (d + 2) + sep.length = r * (d + 2) := by
                simp only [sep, List.length_replicate]
                have : 1 + (r - 1) = r := by omega
                calc (d + 2) + (r - 1) * (d + 2) = (1 + (r - 1)) * (d + 2) := by ring
                  _ = r * (d + 2) := by rw [this]
              have hjslice := joinWith_slice (sep := sep) (xs := Y.map (encPatVec d)) (L := d + 2)
                (fun x hx ↦ by obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; exact encPatVec_length d b)
                (j := j.val) (by simp [s, j.isLt])
              rw [hstep, List.getElem_map] at hjslice
              have hmul : j.val * (r * (d + 2)) + (d + 2) ≤
                  s * (d + 2) + (s - 1) * ((r - 1) * (d + 2)) := by
                have h1' : j.val * (r * (d + 2)) ≤ (s - 1) * (r * (d + 2)) :=
                  Nat.mul_le_mul_right _ (by omega)
                have h2' : (s - 1) * (r * (d + 2)) + (d + 2) =
                    s * (d + 2) + (s - 1) * ((r - 1) * (d + 2)) := by
                  cases hr' : r with
                  | zero => omega
                  | succ r' =>
                    cases hs' : s with
                    | zero => omega
                    | succ s' => simp only [Nat.add_sub_cancel]; ring
                omega
              have hplen : pre.length + j.val * (r * (d + 2)) + (d + 2) ≤ cs.flatten.length := by
                have h1 := congrArg List.length hps
                rw [List.length_append, List.length_append, hP_len] at h1; omega
              have hmatch : (cs.flatten.drop (pre.length + j.val * (r * (d + 2)))).take (d + 2) =
                  encPatVec d Y[j.val] := by
                rw [← hps, List.append_assoc, ← List.drop_drop, List.drop_left,
                  List.drop_append_of_le_length (by rw [hP_len]; omega),
                  List.take_append_of_le_length (by rw [List.length_drop, hP_len]; omega)]
                exact hjslice
              exact align_encPatVec_of_chunks (by omega) hcs_chunk hplen hmatch
            choose idxOf hidx_lt hstart hceq using halign
            have hidx_ne_dol : ∀ j : Fin s, ¬(∀ x ∈ cs[idxOf j]'(hidx_lt j), x = .dollar) := by
              intro j hdol
              have hmem : FourAlpha.hash ∈ cs[idxOf j]'(hidx_lt j) := by
                rw [hceq j]; simp [encPatVec]
              cases hdol .hash hmem
            have hidx_strict : ∀ {j₁ j₂ : Fin s}, j₁.val < j₂.val → idxOf j₁ < idxOf j₂ := by
              intro j₁ j₂ hlt; by_contra hge
              have hm := chunkStart_mono (cs := cs) (by omega : idxOf j₂ ≤ idxOf j₁)
              rw [← hstart j₁, ← hstart j₂] at hm
              have hpos : 0 < r * (d + 2) := by positivity
              have hmul_le : j₂.val * (r * (d + 2)) ≤ j₁.val * (r * (d + 2)) := by omega
              have : j₂.val ≤ j₁.val := Nat.le_of_mul_le_mul_right hmul_le hpos
              omega
            set xLo := 2 * (s - 2) + 2
            set xHi := 2 * (s - 2) + 2 + r
            have hex_in_X : ∃ j : Fin s, xLo ≤ idxOf j ∧ idxOf j < xHi := by
              by_contra hno; push Not at hno
              have hleft_even : ∀ j : Fin s, idxOf j < xLo →
                  idxOf j % 2 = 0 ∧ idxOf j ≤ 2 * (s - 2) := by
                intro j hjlt
                by_cases h1 : idxOf j < 2 * (s - 2)
                · have hget : cs[idxOf j]'(hidx_lt j) = csL1[idxOf j]'(by omega) := by
                    simp only [cs, List.append_assoc]; rw [List.getElem_append_left (by omega)]
                  have hspec := hcsL1 (idxOf j) h1
                  by_cases hev : idxOf j % 2 = 0
                  · exact ⟨hev, by omega⟩
                  · simp only [hev, ↓reduceIte] at hspec
                    exact absurd
                      (fun x hx ↦ List.eq_of_mem_replicate (by rw [hget, hspec] at hx; exact hx))
                      (hidx_ne_dol j)
                · by_cases h2 : idxOf j = 2 * (s - 2)
                  · exact ⟨by omega, by omega⟩
                  · have hget : cs[idxOf j]'(hidx_lt j) =
                        List.replicate (tL * (d + 2)) FourAlpha.dollar := by
                      simp only [cs, List.append_assoc]; rw [List.getElem_append_right (by omega)]
                      have : idxOf j - csL1.length = 1 := by omega
                      simp [this]
                    exact absurd
                      (fun x hx ↦ List.eq_of_mem_replicate (by rw [hget] at hx; exact hx))
                      (hidx_ne_dol j)
              have hright_pos : ∀ j : Fin s, xHi ≤ idxOf j →
                  idxOf j ≥ xHi + 1 ∧ (idxOf j - (xHi + 1)) % 2 = 0 ∧
                    (idxOf j - (xHi + 1)) / 2 < s - 1 := by
                intro j hjge
                set preX := csL1 ++ [wLu, List.replicate (tL * (d + 2)) FourAlpha.dollar] ++ csX
                set sufX := List.replicate (tR * (d + 2)) FourAlpha.dollar :: wRu :: csR2
                have hcs_split : cs = preX ++ sufX := by simp [cs, preX, sufX, List.append_assoc]
                have hpreX_len : preX.length = xHi := by simp [preX, hlenL1, hlenX, xHi]; omega
                have hget_suf : cs[idxOf j]'(hidx_lt j) = sufX[idxOf j - xHi]'(by
                    have hlen : cs.length = xHi + sufX.length := by
                      rw [hcs_split, List.length_append, hpreX_len]
                    have := hidx_lt j; omega) := by
                  have h1 : cs[idxOf j]'(hidx_lt j) = (preX ++ sufX)[idxOf j]'(by
                      rw [← hcs_split]; exact hidx_lt j) := by congr 1
                  rw [h1, List.getElem_append_right (by omega)]; congr 1; omega
                by_cases h1 : idxOf j = xHi
                · have hget : cs[idxOf j]'(hidx_lt j) =
                      List.replicate (tR * (d + 2)) FourAlpha.dollar := by
                    rw [hget_suf]; simp [sufX, h1]
                  exact absurd
                    (fun x hx ↦ List.eq_of_mem_replicate (by rw [hget] at hx; exact hx))
                    (hidx_ne_dol j)
                · by_cases h2 : idxOf j = xHi + 1
                  · refine ⟨by omega, by omega, by omega⟩
                  · have hrem_lt : idxOf j - (xHi + 2) < 2 * (s - 2) := by
                      have hcs_len : cs.length = 2 * (s - 2) + 2 + r + 2 + 2 * (s - 2) := by
                        simp only [cs, List.length_append, List.length_cons, List.length_nil,
                          hlenL1, hlenX, hlenR2]; omega
                      have := hidx_lt j; omega
                    have hget : cs[idxOf j]'(hidx_lt j) =
                        csR2[idxOf j - (xHi + 2)]'(by omega) := by
                      rw [hget_suf]
                      have hsub : idxOf j - xHi = (idxOf j - (xHi + 2)) + 2 := by omega
                      simp only [sufX, hsub, List.getElem_cons_succ]
                    have hspec := hcsR2 (idxOf j - (xHi + 2)) hrem_lt
                    by_cases hev : (idxOf j - (xHi + 2)) % 2 = 0
                    · simp only [hev, ↓reduceIte] at hspec
                      exact absurd
                        (fun x hx ↦ List.eq_of_mem_replicate (by rw [hget, hspec] at hx; exact hx))
                        (hidx_ne_dol j)
                    · refine ⟨by omega, by omega, by omega⟩
              by_cases hallL : idxOf ⟨s - 1, by omega⟩ < xLo
              · have hmono_div : ∀ k : ℕ, (hk : k < s) → k ≤ idxOf ⟨k, hk⟩ / 2 := by
                  intro k; induction k with
                  | zero => intro _; omega
                  | succ k ih =>
                    intro hk
                    have hprev := ih (by omega)
                    have hlt_k := hidx_strict (j₁ := ⟨k, by omega⟩) (j₂ := ⟨k + 1, hk⟩) (by simp)
                    have hlt_all : idxOf ⟨k + 1, hk⟩ < xLo := by
                      by_cases heq : k + 1 = s - 1
                      · simpa [heq] using hallL
                      · exact (hidx_strict (j₁ := ⟨k + 1, hk⟩) (j₂ := ⟨s - 1, by omega⟩)
                          (by simp; omega)).trans hallL
                    have hev1 := (hleft_even ⟨k, by omega⟩ (hlt_k.trans hlt_all)).1
                    have hev2 := (hleft_even ⟨k + 1, hk⟩ hlt_all).1
                    omega
                have hlast := hmono_div (s - 1) (by omega)
                have hle := (hleft_even ⟨s - 1, by omega⟩ hallL).2; omega
              · by_cases hallR : xHi ≤ idxOf ⟨0, by omega⟩
                · have hmono_div : ∀ k : ℕ, (hk : k < s) →
                      k ≤ (idxOf ⟨k, hk⟩ - (xHi + 1)) / 2 := by
                    intro k; induction k with
                    | zero => intro _; omega
                    | succ k ih =>
                      intro hk
                      have hprev := ih (by omega)
                      have hlt_k := hidx_strict (j₁ := ⟨k, by omega⟩) (j₂ := ⟨k + 1, hk⟩) (by simp)
                      have hge1 : xHi ≤ idxOf ⟨k, by omega⟩ := by
                        by_cases hk0 : k = 0
                        · simpa [hk0] using hallR
                        · exact hallR.trans (hidx_strict (j₁ := ⟨0, by omega⟩)
                            (j₂ := ⟨k, by omega⟩) (by simp; omega)).le
                      have hp1 := hright_pos ⟨k, by omega⟩ hge1
                      have hp2 := hright_pos ⟨k + 1, hk⟩ (hge1.trans hlt_k.le)
                      omega
                  have hlast := hmono_div (s - 1) (by omega)
                  have hge_last : xHi ≤ idxOf ⟨s - 1, by omega⟩ :=
                    hallR.trans (hidx_strict (j₁ := ⟨0, by omega⟩)
                      (j₂ := ⟨s - 1, by omega⟩) (by simp; omega)).le
                  have hlt := (hright_pos ⟨s - 1, by omega⟩ hge_last).2.2; omega
                · have hex_jump : ∃ j : ℕ, ∃ hj : j + 1 < s,
                      idxOf ⟨j, by omega⟩ < xLo ∧ xHi ≤ idxOf ⟨j + 1, hj⟩ := by
                    have hlastR : xHi ≤ idxOf ⟨s - 1, by omega⟩ := hno ⟨s - 1, by omega⟩ (by omega)
                    suffices h : ∀ k : ℕ, (hk : k < s) → xHi ≤ idxOf ⟨k, hk⟩ →
                        ∃ j : ℕ, ∃ hj : j + 1 < s,
                          idxOf ⟨j, by omega⟩ < xLo ∧ xHi ≤ idxOf ⟨j + 1, hj⟩ from
                      h (s - 1) (by omega) hlastR
                    intro k; induction k with
                    | zero => intro _ hge; omega
                    | succ k ih =>
                      intro hk hge
                      by_cases hkL : idxOf ⟨k, by omega⟩ < xLo
                      · exact ⟨k, hk, hkL, hge⟩
                      · exact ih (by omega) (hno ⟨k, by omega⟩ (by omega))
                  obtain ⟨j, hj, hjL, hjR⟩ := hex_jump
                  have hst1 := chunkStart_mono (cs := cs) (by omega : idxOf ⟨j, by omega⟩ + 1 ≤ xLo)
                  rw [chunkStart_succ (hidx_lt ⟨j, by omega⟩), hceq ⟨j, by omega⟩,
                    encPatVec_length] at hst1
                  have hst2 := chunkStart_mono (cs := cs) hjR
                  have hgapX : chunkStart cs xLo + r * (d + 2) = chunkStart cs xHi := by
                    set preX := csL1 ++ [wLu, List.replicate (tL * (d + 2)) FourAlpha.dollar]
                    have hpre_len : preX.length = xLo := by simp [preX, hlenL1, xLo]
                    have hcs_eq : cs =
                        (preX ++ csX) ++ ([List.replicate (tR * (d + 2)) FourAlpha.dollar, wRu] ++
                          csR2) := by simp [cs, preX, List.append_assoc]
                    have htake_lo : cs.take xLo = preX := by
                      rw [hcs_eq, List.append_assoc, ← hpre_len, List.take_left]
                    have htake_hi : cs.take xHi = preX ++ csX := by
                      have hlen_px : (preX ++ csX).length = xHi := by
                        simp [hpre_len, hlenX, xHi, xLo, r]
                      rw [hcs_eq, ← hlen_px, List.take_left]
                    simp only [chunkStart, htake_lo, htake_hi, List.map_append, List.sum_append]
                    have hsumX : (csX.map List.length).sum = r * (d + 2) := by
                      rw [← List.length_flatten, length_of_mem_xBlock hwX]
                    rw [hsumX]
                  rw [← hstart ⟨j, by omega⟩] at hst1
                  rw [← hstart ⟨j + 1, hj⟩] at hst2
                  dsimp only at hst1 hst2
                  have hdiff : (j + 1) * (r * (d + 2)) = j * (r * (d + 2)) + r * (d + 2) := by ring
                  omega
            obtain ⟨j, hjLo, hjHi⟩ := hex_in_X
            set i := idxOf j - xLo
            have hi : i < X.length := by omega
            have hget : cs[idxOf j]'(hidx_lt j) = csX[i]'(by omega) := by
              set preL := csL1 ++ [wLu, List.replicate (tL * (d + 2)) FourAlpha.dollar]
              set sufR := [List.replicate (tR * (d + 2)) FourAlpha.dollar, wRu] ++ csR2
              have hpre_len : preL.length = xLo := by simp [preL, hlenL1, xLo]
              have hcs_eq : cs = preL ++ (csX ++ sufR) := by
                simp [cs, preL, sufR, List.append_assoc]
              have h1 : cs[idxOf j]'(hidx_lt j) =
                  (preL ++ (csX ++ sufR))[idxOf j]'(by rw [← hcs_eq]; exact hidx_lt j) := by
                congr 1
              rw [h1, List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
              congr 1; omega
            have hmem : encPatVec d Y[j.val] ∈ (EDString.mk (vecEDSegments d X[i])).language := by
              rw [← hceq j, hget]; exact hcsX i hi
            exact ⟨X[i], List.getElem_mem hi, Y[j.val], List.getElem_mem j.isLt,
              (horth_iff _ (List.getElem_mem hi) _).mp
                ((encPatVec_mem_vecEDSegments_iff d _ _).mp hmem)⟩
        · rintro ⟨a, ha, b, hb, horth⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
          dsimp only at hi hj
          obtain ⟨wL, hwL, hsufL⟩ := joinWith_isSuffix_leftPart d r s hs2 Y rfl hj
          obtain ⟨wR, hwR, hprefR⟩ := joinWith_isPrefix_rightPart d r s hs2 Y rfl hj
          have htL_mem : List.replicate ((r - 1 - i) * (d + 2)) FourAlpha.dollar ∈
              (padEDSegment d r hrpos).strings :=
            Finset.mem_image.mpr ⟨r - 1 - i, Finset.mem_range.mpr (by omega), rfl⟩
          have htR_mem : List.replicate (i * (d + 2)) FourAlpha.dollar ∈
              (padEDSegment d r hrpos).strings :=
            Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
          let ws : List (List FourAlpha) := (List.finRange r).map fun k ↦
            if k.val = i then encPatVec d Y[j] else dollarBlock d
          have hws_mem : ws.flatten ∈ (EDString.mk (X.flatMap (vecEDSegments d))).language := by
            rw [mem_xBlock_iff]
            refine ⟨ws, by simp [ws, r], fun k hk ↦ ?_, rfl⟩
            simp only [ws, List.getElem_map, List.getElem_finRange]
            split_ifs with hki
            · simp only [Fin.val_cast] at hki; subst hki
              exact (encPatVec_mem_vecEDSegments_iff d X[k] Y[j]).mpr
                ((horth_iff _ (List.getElem_mem hk) _).mpr horth)
            · exact dollarBlock_mem_vecEDSegments d X[k]
          have hws_eq : ws.flatten =
              List.replicate (i * (d + 2)) FourAlpha.dollar ++ encPatVec d Y[j] ++
                List.replicate ((r - 1 - i) * (d + 2)) FourAlpha.dollar := by
            have hsplit : ws = ws.take i ++ [ws[i]'(by simp [ws]; omega)] ++ ws.drop (i + 1) := by
              have hdrop := List.drop_eq_getElem_cons (l := ws) (i := i) (by simp [ws]; omega)
              rw [List.append_assoc, List.singleton_append, ← hdrop, List.take_append_drop]
            have htake : ws.take i = List.replicate i (dollarBlock d) := by
              apply List.ext_getElem
              · simp [ws]; omega
              · intro k _ h₂
                simp only [List.getElem_take, List.getElem_replicate, ws, List.getElem_map,
                  List.getElem_finRange]
                have hne : k ≠ i := by simp at h₂; omega
                simp [hne]
            have hdrop : ws.drop (i + 1) = List.replicate (r - 1 - i) (dollarBlock d) := by
              apply List.ext_getElem
              · simp [ws]; omega
              · intro k _ _
                simp only [List.getElem_drop, List.getElem_replicate, ws, List.getElem_map,
                  List.getElem_finRange]
                have hne : i + 1 + k ≠ i := by omega
                simp [hne]
            have hrep_flat : ∀ t : ℕ, (List.replicate t (dollarBlock d)).flatten =
                List.replicate (t * (d + 2)) FourAlpha.dollar := by
              intro t; induction t with
              | zero => simp
              | succ t iht =>
                rw [List.replicate_succ, List.flatten_cons, iht, dollarBlock, ← List.replicate_add]
                congr 1; ring
            conv_lhs => rw [hsplit]
            rw [List.flatten_append, List.flatten_append, List.flatten_singleton, htake, hdrop,
              hrep_flat, hrep_flat]; simp [ws]
          set wMid := List.replicate ((r - 1 - i) * (d + 2)) FourAlpha.dollar ++ ws.flatten ++
            List.replicate (i * (d + 2)) FourAlpha.dollar
          have hwMid_mem : wMid ∈
              (EDString.mk ([padEDSegment d r hrpos] ++ X.flatMap (vecEDSegments d) ++
                [padEDSegment d r hrpos])).language :=
            mem_ed_language_append.mpr ⟨_, mem_ed_language_append.mpr
              ⟨_, mem_ed_language_singleton.mpr htL_mem, ws.flatten, hws_mem, rfl⟩,
              _, mem_ed_language_singleton.mpr htR_mem, rfl⟩
          have hwMid_eq : wMid = sep ++ encPatVec d Y[j] ++ sep := by
            simp only [wMid, hws_eq, sep, List.append_assoc]
            rw [← List.append_assoc (List.replicate ((r - 1 - i) * (d + 2)) FourAlpha.dollar)
              (List.replicate (i * (d + 2)) FourAlpha.dollar), ← List.replicate_add]
            have h1 : (r - 1 - i) * (d + 2) + i * (d + 2) = (r - 1) * (d + 2) := by
              rw [← Nat.add_mul, show (r - 1 - i) + i = r - 1 by omega]
            rw [h1]
          set wFull := (wL ++ wMid) ++ wR
          have hwFull_mem : wFull ∈ (EDString.mk
              ((repeatList (s - 2) (univEDSegments d ++ [sepEDSegment d r]) ++ univEDSegments d) ++
                ([padEDSegment d r hrpos] ++ X.flatMap (vecEDSegments d) ++
                  [padEDSegment d r hrpos]) ++
                (univEDSegments d ++
                  repeatList (s - 2) ([sepEDSegment d r] ++ univEDSegments d)))).language :=
            mem_ed_language_append.mpr ⟨wL ++ wMid,
              mem_ed_language_append.mpr ⟨wL, hwL, wMid, hwMid_mem, rfl⟩, wR, hwR, rfl⟩
          refine ⟨wFull, hwFull_mem, ?_⟩
          have hP_split := joinWith_split (sep := sep) (xs := Y.map (encPatVec d)) (j := j)
            (by simp [hj])
          simp only [List.getElem_map, List.length_map] at hP_split
          obtain ⟨uL, huL⟩ := hsufL
          obtain ⟨vR, hvR⟩ := hprefR
          change joinWith sep (Y.map (encPatVec d)) <:+: wFull
          rw [hP_split]
          by_cases hj0 : j = 0 <;> by_cases hje : j + 1 = Y.length
          · omega
          · subst hj0
            have hje' : 0 + 1 ≠ s := hje
            simp only [↓reduceIte, hje, List.nil_append]
            simp only [hje', ↓reduceIte] at hvR
            exact ⟨wL ++ sep, vR, by simp only [wFull, hwMid_eq, ← hvR, sep, List.append_assoc]⟩
          · simp only [hj0, hje, ↓reduceIte, List.append_nil]
            simp only [hj0, ↓reduceIte] at huL
            exact ⟨uL, sep ++ wR, by simp only [wFull, hwMid_eq, ← huL, sep, List.append_assoc]⟩
          · simp only [hj0, hje, ↓reduceIte]
            have hje' : j + 1 ≠ s := hje
            simp only [hj0, ↓reduceIte] at huL
            simp only [hje', ↓reduceIte] at hvR
            exact ⟨uL, vR, by simp only [wFull, hwMid_eq, ← huL, ← hvR, sep, List.append_assoc]⟩

end LanguageProperties

section QuantitativeBounds

private lemma sum_map_flatMap {α β : Type*} (f : α → List β) (g : β → ℕ) (xs : List α) :
    ((xs.flatMap f).map g).sum = (xs.map fun a ↦ ((f a).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma vecEDSegments_size_le (d : ℕ) (a : List Bool) :
    (EDString.mk (vecEDSegments d a)).size ≤ 3 * d + 4 := by
  simp only [EDString.size_mk, vecEDSegments, List.map_cons, List.map_append, List.map_map,
    List.map_nil, List.sum_cons, List.sum_append, List.sum_nil, charSeg_size, Function.comp_def]
  have hcard2 : ({FourAlpha.hash, FourAlpha.dollar} : Finset FourAlpha).card = 2 := by decide
  rw [hcard2]
  have hmid : ((List.range d).map fun j ↦
      (if a.getD j false then charSeg {.zero, .dollar} (by simp)
       else charSeg {.zero, .one, .dollar} (by simp)).size).sum ≤ 3 * d := by
    calc ((List.range d).map fun j ↦
          (if a.getD j false then charSeg {.zero, .dollar} (by simp)
           else charSeg {.zero, .one, .dollar} (by simp)).size).sum
        ≤ ((List.range d).map fun _ ↦ 3).sum := by
          apply List.sum_le_sum; intro j _; split_ifs <;> (rw [charSeg_size]; decide)
      _ = 3 * d := by simp [Nat.mul_comm]
  omega

private lemma univEDSegments_size_le (d : ℕ) :
    (EDString.mk (univEDSegments d)).size ≤ 2 * d + 2 := by
  simp only [EDString.size_mk, univEDSegments, List.map_cons, List.map_append, List.map_replicate,
    List.map_nil, List.sum_cons, List.sum_append, List.sum_replicate, List.sum_nil,
    smul_eq_mul, charSeg_size]
  have hc1 : ({FourAlpha.hash} : Finset FourAlpha).card = 1 := by decide
  have hc2 : ({FourAlpha.zero, FourAlpha.one} : Finset FourAlpha).card = 2 := by decide
  rw [hc1, hc2]; omega

private lemma padEDSegment_size_le (d r : ℕ) (hr : 0 < r) :
    (padEDSegment d r hr).size ≤ r ^ 2 * (d + 2) := by
  rw [EDSegment.size_eq_sum]; unfold padEDSegment
  have hle : ∑ s ∈ (Finset.range r).image (fun t ↦ List.replicate (t * (d + 2)) FourAlpha.dollar),
        max s.length 1 ≤
      ∑ t ∈ Finset.range r, max (List.replicate (t * (d + 2)) FourAlpha.dollar).length 1 :=
    Finset.sum_image_le_of_nonneg (fun _ _ ↦ Nat.zero_le _)
  refine hle.trans ?_
  calc ∑ t ∈ Finset.range r, max (List.replicate (t * (d + 2)) FourAlpha.dollar).length 1
      ≤ ∑ _t ∈ Finset.range r, (r * (d + 2)) := by
        apply Finset.sum_le_sum; intro t ht; rw [Finset.mem_range] at ht
        simp only [List.length_replicate]
        have h1 : t * (d + 2) ≤ r * (d + 2) := Nat.mul_le_mul_right _ (le_of_lt ht)
        have h2 : 1 ≤ r * (d + 2) := by nlinarith
        omega
    _ = r ^ 2 * (d + 2) := by simp [sq, Nat.mul_assoc]

private lemma sepEDSegment_size_le (d r : ℕ) :
    (sepEDSegment d r).size ≤ r * (d + 2) + 1 := by
  rw [EDSegment.size_eq_sum]; unfold sepEDSegment
  simp only [Finset.sum_singleton, List.length_replicate]
  have : (r - 1) * (d + 2) ≤ r * (d + 2) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  omega

private lemma repeatList_size (k : ℕ) (segs : List (EDSegment FourAlpha)) :
    (EDString.mk (repeatList k segs)).size = k * (EDString.mk segs).size := by
  rw [EDString.size_mk, EDString.size_mk]
  induction k with
  | zero => simp [repeatList]
  | succ k ih =>
    simp only [repeatList, List.replicate_succ, List.flatten_cons, List.map_append,
      List.sum_append] at ih ⊢
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Length bound for Theorem 7 (`main.tex:330-332`): `n = |T| = O(d (|X| + |Y|))`. -/
theorem ovToEDText_length_le (d : ℕ) (X : List (List Bool)) (s : ℕ) :
    (ovToEDText d X s).length ≤ 4 * (d + 2) * (X.length + s) + 1 := by
  unfold ovToEDText
  split_ifs with hr0 hs0 hs1
  · simp [EDString.length_mk]
  · simp [EDString.length_mk]
  · simp only [EDString.length_mk, List.length_flatMap]
    have hmap : X.map (fun a ↦ (vecEDSegments d a).length) = List.replicate X.length (d + 2) := by
      apply List.ext_getElem <;> simp [vecEDSegments_length]
    rw [hmap, List.sum_replicate, smul_eq_mul]; nlinarith
  · simp only [EDString.length_mk, List.length_append, repeatList_length, univEDSegments_length,
      List.length_singleton, List.length_flatMap]
    have hmap : X.map (fun a ↦ (vecEDSegments d a).length) = List.replicate X.length (d + 2) := by
      apply List.ext_getElem <;> simp [vecEDSegments_length]
    rw [hmap, List.sum_replicate, smul_eq_mul]
    have hs2 : 2 ≤ s := by omega
    have h1 : (s - 2) * (d + 2 + 1) + 2 * (d + 2 + 1) = s * (d + 2 + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hs2]
    have h2 : (s - 2) * (1 + (d + 2)) + 2 * (1 + (d + 2)) = s * (1 + (d + 2)) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hs2]
    nlinarith

/-- Pattern-length bound for Theorem 7 (`main.tex:330-332`): `m = |P| = O(d |X| |Y|)`. -/
theorem ovToEDPattern_length_le (d r : ℕ) (Y : List (List Bool)) :
    (ovToEDPattern d r Y).length ≤ (d + 2) * (r * Y.length) + 2 := by
  unfold ovToEDPattern
  split_ifs with h0
  · simp
  · push Not at h0
    rw [joinWith_length (L := d + 2) (by simp; omega)]
    · simp only [List.length_map, List.length_replicate]
      have h2 : Y.length * (d + 2) + (Y.length - 1) * ((r - 1) * (d + 2)) =
          (r * Y.length - r + 1) * (d + 2) := by
        have hr1 : r = (r - 1) + 1 := by omega
        have hs1 : Y.length = (Y.length - 1) + 1 := by omega
        have hsub : r * Y.length - r + 1 = Y.length + (Y.length - 1) * (r - 1) := by
          conv_lhs => rw [hr1, hs1]
          ring_nf; omega
        rw [hsub]; ring
      have h3 : r * Y.length - r + 1 ≤ r * Y.length := by
        have : r ≤ r * Y.length := Nat.le_mul_of_pos_right r (Nat.pos_of_ne_zero h0.2)
        omega
      have h4 := Nat.mul_le_mul_right (d + 2) h3
      linarith [h2, h4, show (r * Y.length) * (d + 2) = (d + 2) * (r * Y.length) by ring]
    · intro x hx; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; exact encPatVec_length d b

/-- General size bound for Theorem 7 (`main.tex:330-332`):
`N = ‖T‖ = O(d (|X|^2 + |X| |Y| + |Y|))`. -/
theorem ovToEDText_size_le (d : ℕ) (X : List (List Bool)) (s : ℕ) :
    (ovToEDText d X s).size ≤ 6 * (d + 2) * (X.length ^ 2 + X.length * s + s) + 1 := by
  unfold ovToEDText
  split_ifs with hr0 hs0 hs1
  · simp [EDString.size_mk, charSeg_size]
  · simp [EDString.size_mk, charSeg_size]
  · rw [EDString.size_mk, sum_map_flatMap]
    have hX : (X.map fun a ↦ ((vecEDSegments d a).map EDSegment.size).sum).sum ≤
        X.length * (3 * d + 4) := by
      calc (X.map fun a ↦ ((vecEDSegments d a).map EDSegment.size).sum).sum
          ≤ (X.map fun _ ↦ 3 * d + 4).sum :=
            List.sum_le_sum fun a _ ↦ vecEDSegments_size_le d a
        _ = X.length * (3 * d + 4) := by simp
    have hsq : X.length ≤ X.length ^ 2 := by nlinarith
    have h34 : 3 * d + 4 ≤ 3 * (d + 2) := by omega
    have hmul : X.length * (3 * d + 4) ≤ X.length ^ 2 * (3 * (d + 2)) := Nat.mul_le_mul hsq h34
    have hbd : X.length ^ 2 * (3 * (d + 2)) ≤
        6 * (d + 2) * (X.length ^ 2 + X.length * s + s) := by
      calc X.length ^ 2 * (3 * (d + 2)) = (d + 2) * (3 * X.length ^ 2) := by ring
        _ ≤ (d + 2) * (6 * (X.length ^ 2 + X.length * s + s)) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = 6 * (d + 2) * (X.length ^ 2 + X.length * s + s) := by ring
    omega
  · have hrpos : 0 < X.length := Nat.pos_of_ne_zero hr0
    have hs2 : 2 ≤ s := by omega
    have happend : ∀ A B : List (EDSegment FourAlpha),
        (EDString.mk (A ++ B)).size = (EDString.mk A).size + (EDString.mk B).size := by
      intro A B; simp [EDString.size_mk]
    simp only [happend, repeatList_size]
    have hU := univEDSegments_size_le d
    have hF := sepEDSegment_size_le d X.length
    have hW := padEDSegment_size_le d X.length hrpos
    have hsingle : ∀ seg : EDSegment FourAlpha, (EDString.mk [seg]).size = seg.size := by
      intro seg; simp [EDString.size_mk]
    simp only [hsingle]
    have hX : (EDString.mk (X.flatMap (vecEDSegments d))).size ≤ X.length * (3 * d + 4) := by
      rw [EDString.size_mk, sum_map_flatMap]
      calc (X.map fun a ↦ ((vecEDSegments d a).map EDSegment.size).sum).sum
          ≤ (X.map fun _ ↦ 3 * d + 4).sum :=
            List.sum_le_sum fun a _ ↦ vecEDSegments_size_le d a
        _ = X.length * (3 * d + 4) := by simp
    have hs_le : s - 2 ≤ s := Nat.sub_le _ _
    have hUF : (s - 2) * ((EDString.mk (univEDSegments d)).size + (sepEDSegment d X.length).size) ≤
        s * (2 * d + 2 + X.length * (d + 2) + 1) :=
      Nat.mul_le_mul hs_le (by omega)
    have hFU : (s - 2) * ((sepEDSegment d X.length).size + (EDString.mk (univEDSegments d)).size) ≤
        s * (X.length * (d + 2) + 1 + 2 * d + 2) :=
      Nat.mul_le_mul hs_le (by omega)
    have hsq : X.length ≤ X.length ^ 2 := by nlinarith
    have hsd : 2 * d ≤ s * d := Nat.mul_le_mul_right d hs2
    nlinarith

/-- Sharp size bound for Theorem 7 (`main.tex:330-332`) when `|Y| ≤ |X|` (including balanced OV
instances `|X| = |Y| = n` from `main.tex:314`): `N = ‖T‖ = O(d (|X|^2 + |Y|))`. -/
theorem ovToEDText_size_le_of_le (d : ℕ) (X : List (List Bool)) {s : ℕ} (hle : s ≤ X.length) :
    (ovToEDText d X s).size ≤ 12 * (d + 2) * (X.length ^ 2 + s) + 1 := by
  have h1 := ovToEDText_size_le d X s
  have hmul : X.length * s ≤ X.length ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ hle
  nlinarith

/-- **Theorem 7 (`main.tex:330-332`, recalling [Gibney2020])**: OV-indexing on vector sets
`X, Y ⊆ {0, 1}^d` reduces to ED-indexing over a 4-letter alphabet (`Fintype.card FourAlpha = 4`)
with an ED text `T` of length `n = O(d (|X| + |Y|))` and size `N = O(d (|X|^2 + |X| |Y| + |Y|))`
(tightening to `N = O(d (|X|^2 + |Y|))` whenever `|Y| ≤ |X|`), and a single solid query pattern `P`
of length `m = O(d |X| |Y|)`. -/
theorem theorem_ov_to_ed_reduction (d : ℕ) (X Y : List (List Bool))
    (hX : ∀ a ∈ X, a.length ≤ d) :
    Fintype.card FourAlpha = 4 ∧
      ((ovToEDText d X Y.length).Occurs (ovToEDPattern d X.length Y) ↔ (X, Y) ∈ OV) ∧
      (ovToEDText d X Y.length).length ≤ 4 * (d + 2) * (X.length + Y.length) + 1 ∧
      (ovToEDPattern d X.length Y).length ≤ (d + 2) * (X.length * Y.length) + 2 ∧
      (ovToEDText d X Y.length).size ≤
        6 * (d + 2) * (X.length ^ 2 + X.length * Y.length + Y.length) + 1 ∧
      (Y.length ≤ X.length →
        (ovToEDText d X Y.length).size ≤ 12 * (d + 2) * (X.length ^ 2 + Y.length) + 1) :=
  ⟨card_fourAlpha, ovToED_occurs_iff d X Y hX, ovToEDText_length_le d X Y.length,
    ovToEDPattern_length_le d X.length Y, ovToEDText_size_le d X Y.length,
    fun hle ↦ ovToEDText_size_le_of_le d X hle⟩

end QuantitativeBounds

end Papers.arxiv_2607_08566
